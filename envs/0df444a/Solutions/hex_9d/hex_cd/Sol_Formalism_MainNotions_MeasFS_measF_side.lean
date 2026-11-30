-- Prove2me | solution 1 for Formalism.MainNotions.MeasFS.measF_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:02:14.965132+00:00
-- url     : https://prove2.me/submissions/14dc7eed-16db-49f6-9572-b90425ebacc1

import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Definitions.hex_6d.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPi
import Definitions.hex_ff.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_ExpUpper
import Definitions.hex_4d.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_LieNUpper
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_88.hex_13.Def_Formalism_PeriodIntegrals_BesselPeriodGGP
import Definitions.hex_d6.hex_7b.Def_Formalism_PeriodIntegrals_IsLowUnitH
import Definitions.hex_da.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_IsHaarOnUWsetOfIsHaarOnOfUnivEqOne
import Theorems.hex_3a.hex_c1.Thm_Formalism_MainNotions_MeasFS_rmul_meas
import Theorems.hex_85.hex_7b.Thm_Formalism_MainNotions_MeasFS_measPresN_conj_of
import Theorems.hex_13.hex_a5.Thm_Formalism_MainNotions_MeasFS_measPresN_inv_of
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_bf.hex_ec.Thm_Formalism_FourierDecayAlt_P_haar_measure_inversion
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_25.hex_87.Thm_P2M_Formalism_MainNotions_BridgeLemma__hu_haarUp_dec7df511950
import Theorems.hex_5d.hex_10.Thm_PI_WBL_Cv_measF_of
import Theorems.hex_13.hex_20.Thm_PI_WBL_Cv_measurable_matInv
import Theorems.hex_de.hex_3b.Thm_PI_WBL_Cv_piContAll


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.MeasFS
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.MainNotions.MeasFS
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {u : Fin k → ℝ} {Wp : Type} [NormedAddCommGroup Wp]
    [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    {π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wp →L[ℂ] Wp)} {μW μN : Measure (Mt k r)}
    (hz : inWb k r z) (hT : 0 < Tz k r z) (hπ : PI.UpqRep.IsHCTypeW k r z u π)
    (hW : PI.BesselPeriodGGP.IsHaarOn (UWset k r z) μW) (hN : PI.BesselPeriodGGP.IsHaarOn (Nset k r) μN) :
    PI.WBL.Cv.MeasF z π μW μN := by
  have hW' : Formalism.MainNotions.S.IsHaarOn (UWset k r z) μW := ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2⟩
  have hN' : Formalism.MainNotions.S.IsHaarOn (Nset k r) μN := ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2⟩
  have hWc := Formalism.MainNotions.BridgeLemma₃.hu_haarUp.1 k r z μW hz hT hW'
  have hNc := Formalism.MainNotions.BridgeLemma₃.hu_haarUp.2 k r μN hN'
  haveI : SigmaFinite μW := hW.1
  haveI : SigmaFinite μN := hN.1
  exact PI.WBL.Cv.measF_of (fun h hh => ⟨rmul_meas h, hWc.right h hh⟩)
    ⟨PI.WBL.Cv.measurable_matInv, Formalism.FourierDecayAlt.P.haar_measure_inversion k r _ μW (Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z) hWc⟩
    hW.2.2.1 hN.2.2.1 (measPresN_conj_of hNc hz hT) (measPresN_inv_of hNc hz hT)
    (PI.WBL.Cv.piContAll k r z u Wp π hz hT hπ)
end Formalism.MainNotions.MeasFS
