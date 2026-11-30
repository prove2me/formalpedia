-- Prove2me | solution 1 for PI.WBL.Cv.BeC.herm_of_aesm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:38:14.411314+00:00
-- url     : https://prove2.me/submissions/34bdbdb0-8904-461f-b67a-70f01b9aec11

import Definitions.hex_da.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PsiMulStar
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_44.hex_1d.Thm_PI_WBL_Cv_beF_tInv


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
open PI PI.WBL PI.WBL.Cv PI.WBL.Cv.BeC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.Cv
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace PI.WBL.Cv.BeC
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    (μW μN : Measure (Mt k r)) [SFinite μN] (σ : Mx k r → (H →L[ℂ] H))
    (hG : GrpF k r z) (hσ : SigU σ) (hπ : PiU z π) (hψ : PsiF k r z c) (hM : MeasF z π μW μN) (w v : H)
    (hm : AEStronglyMeasurable (beF z c π σ v w) (μW.prod μN)) :
    ContinuousLinearMap.adjoint (be z c π μW μN σ w v) = be z c π μW μN σ v w := by
  have hT := hM.2.2.1
  have key : ∀ᵐ p ∂(μW.prod μN), adjR Wp (beF z c π σ w v p) = beF z c π σ v w (tInv p) := by
    filter_upwards [hM.1] with p hp
    exact (beF_tInv z c π σ hG hσ hπ hψ w v p hp).symm
  have hmap : ∫ p, beF z c π σ v w (tInv p) ∂(μW.prod μN) = be z c π μW μN σ v w := by
    rw [← integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hm), hT.map_eq]
    rfl
  show adjR Wp (∫ p, beF z c π σ w v p ∂(μW.prod μN)) = _
  rw [← (adjR Wp).integral_comp_comm, integral_congr_ae key, hmap]
end PI.WBL.Cv.BeC
