-- Prove2me | solution 1 for PI.WBL.Cv.convAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:46:29.374949+00:00
-- url     : https://prove2.me/submissions/f8756b1e-1a00-4c88-a5c9-67d4ecd1fd9d

import Definitions.hex_a1.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_OpNormLeOneOfIso
import Definitions.hex_da.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PsiMulStar
import Theorems.hex_6c.hex_35.Thm_PI_WBL_Cv_conv_equiv
import Theorems.hex_31.hex_ef.Thm_PI_WBL_Cv_conv_herm
import Theorems.hex_0e.hex_8b.Thm_PI_WBL_Cv_conv_cont
import Theorems.hex_c3.hex_5c.Thm_PI_WBL_Cv_conv_int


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
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    (μW μN : Measure (Mt k r)) [SFinite μN] (σ : Mx k r → (H →L[ℂ] H))
    (hG : GrpF k r z) (hσ : SigU σ) (hπ : PiU z π) (hψ : PsiF k r z c) (hM : MeasF z π μW μN)
    (hD : DecayAt μW μN σ) : ConvAt z c π μW μN σ := by
  exact ⟨conv_int z c π μW μN σ hG hπ hM hD, conv_cont z c π μW μN σ hG hπ hM hD,
    conv_equiv z c π μW μN σ hG hσ hπ hψ hM hD, conv_herm z c π μW μN σ hG hσ hπ hψ hM hD⟩
end PI.WBL.Cv
