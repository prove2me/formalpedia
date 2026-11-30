-- Prove2me | solution 1 for PI.WBL.Cv.BeC.beConv_of_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:41:39.083137+00:00
-- url     : https://prove2.me/submissions/a0902e41-8d41-4390-a5ed-b6a7874b7da4

import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Definitions.hex_76.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KfinOfMemLowKSub
import Definitions.hex_b4.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_IntegrandCont
import Theorems.hex_d6.hex_9b.Thm_PI_WBL_Cv_BeC_beConv_of
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_67.hex_6d.Thm_Formalism_MainNotions_DoubleDerivativeSmoothness_kfinHpk_of_lowUnitH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv PI.WBL.Cv.BeC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.Cv
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace PI.WBL.Cv.BeC
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    (μW μN : Measure (Mt k r)) [SFinite μN] (σ : Mx k r → (H →L[ℂ] H)) (a : ℝ) {w0 : H}
    {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
    (hG : GrpF k r z) (hσ : SigU σ) (hπ : PiU z π) (hψ : PsiF k r z c) (hM : MeasF z π μW μN)
    (hcont : ∀ w : H, ContinuousOn (fun g => σ g w) (UH (Hpk k r))) (ha : 1 ≤ a)
    (hgr : Integrable (fun p : Mt k r × Mt k r => Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (1 - a))
      (μW.prod μN))
    (hI3 : DecInf σ a) (hw0 : IsLowUnitH k r ε lam σ w0) : BeConvAt z c π μW μN σ w0 :=
  beConv_of z c π μW μN σ a hG hσ hπ hψ hM hcont ha hgr hI3 (Formalism.MainNotions.DoubleDerivativeSmoothness.kfinHpk_of_lowUnitH hw0)
end PI.WBL.Cv.BeC
