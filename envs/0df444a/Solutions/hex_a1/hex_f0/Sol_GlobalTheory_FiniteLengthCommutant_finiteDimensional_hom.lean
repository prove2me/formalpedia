-- Prove2me | solution 1 for GlobalTheory.FiniteLengthCommutant.finiteDimensional_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:12.971249+00:00
-- url     : https://prove2.me/submissions/d5372f0c-1e68-4b08-b436-a2e1d162bbf5

import Mathlib
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
import Theorems.hex_8c.hex_6f.Thm_GlobalTheory_FiniteLengthCommutant_finiteDimensional_of_exact
import Theorems.hex_2e.hex_88.Thm_GlobalTheory_FiniteLengthCommutant_finiteDimensional_hom_of_simple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteLengthCommutant
variable {R : Type} [Ring R] [Algebra ℂ R]
namespace GlobalTheory.FiniteLengthCommutant
theorem _root_.solution (N : Type) [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N]
    (hN : IsFiniteLength R N) (M : Type) [AddCommGroup M] [Module R M] (hM : IsFiniteLength R M) :
    ∀ [Module ℂ M] [IsScalarTower ℂ R M], Module.rank ℂ M ≤ Cardinal.aleph0 → FiniteDimensional ℂ (M →ₗ[R] N) := by
  induction hM with
  | of_subsingleton => intro _ _ _; infer_instance
  | @of_simple_quotient M _ _ P _ _ ih =>
    intro _ _ hr
    haveI := ih ((Submodule.rank_le (P.restrictScalars ℂ)).trans hr)
    haveI := finiteDimensional_hom_of_simple (R := R) (M ⧸ P)
      ((LinearMap.rank_le_of_surjective (P.mkQ.restrictScalars ℂ) P.mkQ_surjective).trans hr) N hN
    refine finiteDimensional_of_exact (LinearMap.lcomp ℂ N P.mkQ) (LinearMap.lcomp ℂ N P.subtype) ?_
    intro b hb
    refine ⟨P.liftQ b fun x hx => ?_, by ext x; rfl⟩
    exact congrArg (fun u : P →ₗ[R] N => u ⟨x, hx⟩) hb
end GlobalTheory.FiniteLengthCommutant
