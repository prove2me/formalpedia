-- Prove2me | solution 1 for PI.WBL.Cv.adjoint_eq_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:40:52.520499+00:00
-- url     : https://prove2.me/submissions/d581f755-cf92-4492-a513-a286e5b461e2

import Definitions.hex_c9.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PartAIff
import Definitions.hex_a1.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_OpNormLeOneOfIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace PI.WBL.Cv
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) (hA : ∀ x, ‖A x‖ = ‖x‖) (hAB : A.comp B = 1) : ContinuousLinearMap.adjoint A = B := by
  have h1 : (ContinuousLinearMap.adjoint A).comp A = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self A).1 hA
  ext x
  have e1 : A (B x) = x := by
    rw [← ContinuousLinearMap.comp_apply, hAB, ContinuousLinearMap.one_apply]
  calc ContinuousLinearMap.adjoint A x = ContinuousLinearMap.adjoint A (A (B x)) := by rw [e1]
    _ = ((ContinuousLinearMap.adjoint A).comp A) (B x) := rfl
    _ = B x := by rw [h1, ContinuousLinearMap.one_apply]
end PI.WBL.Cv
