/-
  Yanasse item 93: B_reprove
  Schema 168: enter (arity=1, uses_lemma=True)
  Source: Mathlib.NumberTheory (LSeries, JacobiSum, NumberField)
  Target: Mathlib.Dynamics (BirkhoffSum/Average)

  Reproving birkhoffAverage_add using the `enter` conv-mode navigation
  pattern from NumberTheory proofs. The source proofs use `enter` to
  navigate into deeply nested products/sums (e.g., ∏' (p : Primes) (k : ℕ),
  f(↑p ^ (k + 2))) to perform surgical rewrites on inner terms.
  Here we apply the same pattern to navigate inside Birkhoff averaging.
-/
import Mathlib.Dynamics.BirkhoffSum.Average

open Finset

section

variable (R : Type*) {α M : Type*} [DivisionSemiring R] [AddCommMonoid M] [Module R M]

/-
  Primary proof: `enter [2]` navigates past the scalar multiplication
  (↑n)⁻¹ • _ to reach the birkhoffSum subterm, then rewrites using
  birkhoffSum_add' (linearity of birkhoffSum). Finally smul_add closes.

  This mirrors the NumberTheory pattern where `enter` navigates past
  outer operations (products, sums, scalar multiplications) to reach
  the specific subterm where a rewrite is needed.

  Source pattern example (jacobiSum_mul_nontrivial):
    conv => enter [2, 2, t, 1, 2, x, 2]; rw [← mul_assoc, mul_comm (χ x) (φ t)]
  navigates into ∑_t (∑_x χ(x) * φ(t) * ...) * ψ(t) to commute factors.

  Target analog:
    conv_lhs => enter [2]; rw [birkhoffSum_add']
  navigates into (↑n)⁻¹ • birkhoffSum(g + g')(n)(x) to decompose the sum.
-/
lemma birkhoffAverage_add_via_enter {f : α → α} {g g' : α → M} :
    birkhoffAverage R f (g + g') = birkhoffAverage R f g + birkhoffAverage R f g' := by
  funext n x
  simp only [birkhoffAverage, Pi.add_apply]
  conv_lhs => enter [2]; rw [birkhoffSum_add']
  exact smul_add _ _ _

end
