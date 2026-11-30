-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.exists_monic_aeval_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:37:21.0161+00:00
-- url     : https://prove2.me/submissions/d064c33e-f28d-4dbb-bc3b-a64898652993

import Mathlib
import Definitions.hex_4f.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosureOrbits_FinClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {Γ : Type*}
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] (C : Module.End ℂ V) (N : Submodule ℂ V)
    [FiniteDimensional ℂ (V ⧸ N)] (hN : ∀ x ∈ N, C x ∈ N) :
    ∃ q : Polynomial ℂ, q.Monic ∧ 0 < q.natDegree ∧ ∀ x, Polynomial.aeval C q x ∈ N := by
  set D : Module.End ℂ (V ⧸ N) := N.mapQ N C hN with hD
  have hint : ∀ (p : Polynomial ℂ) x, N.mkQ (Polynomial.aeval C p x) = Polynomial.aeval D p (N.mkQ x) := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => intro x; simp
    | add p q hp hq => intro x; simp only [map_add, LinearMap.add_apply, hp, hq]
    | monomial n a h =>
      intro x
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (Polynomial.aeval D), Polynomial.aeval_X, Polynomial.aeval_X,
        Module.End.mul_apply, Module.End.mul_apply, h]
      rfl
  refine ⟨Polynomial.X * D.charpoly, Polynomial.monic_X.mul D.charpoly_monic, ?_, fun x => ?_⟩
  · rw [Polynomial.monic_X.natDegree_mul D.charpoly_monic, Polynomial.natDegree_X]
    omega
  · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, hint, map_mul, LinearMap.aeval_self_charpoly, mul_zero]
    rfl
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
