-- Prove2me | solution 1 for GlobalTheory.TautFlag.flagBc_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:39:31.83585+00:00
-- url     : https://prove2.me/submissions/9b87850f-5ec6-4ca3-a4fc-c9f41b836137

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_34.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectiveLine
import Definitions.hex_d2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedFirstIsometricDualO1Statement
import Definitions.hex_26.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSecondIsometricO1Statement
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixGreenValueStatement
import Definitions.hex_fc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcMeasUniv
import Theorems.hex_94.hex_da.Thm_GlobalTheory_TautFlag_bcMeas_univ
import Theorems.hex_68.hex_07.Thm_GlobalTheory_Met_bcMeas_rank_zero
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.ProjSpace GlobalTheory.HermFrame GlobalTheory.ArInt
open GlobalTheory GlobalTheory.TautFlag
namespace GlobalTheory.TautFlag
theorem _root_.solution : stdH.h.FlagBcFinite flag ∧ stdH.h.flagBc flag = 1 := by
  have e (σ) : ((stdH.h.stepMet flag 0).met σ).bcMeas (VMetric.stepSeq_shortExact flag 0)
      (flag.isVB (Fin.castSucc 0)) (flag.isVB_gr 0) = 0 := Met.bcMeas_rank_zero _ _ _
  have e' (σ) : ((stdH.h.stepMet flag 1).met σ).bcMeas (VMetric.stepSeq_shortExact flag 1)
      (flag.isVB (Fin.castSucc 1)) (flag.isVB_gr 1) Set.univ = 1 := bcMeas_univ σ
  refine ⟨Fin.forall_fin_two.2 ⟨fun σ => ?_, fun σ => ?_⟩, ?_⟩
  · exact (congrArg (fun μ : Measure _ => μ Set.univ) (e σ)).trans_ne ENNReal.zero_ne_top
  · exact (e' σ).trans_ne ENNReal.one_ne_top
  · rw [VMetric.flagBc, Fin.sum_univ_two]
    refine (congrArg₂ (· + ·) (finsum_eq_zero_of_forall_eq_zero fun σ => ?_)
      ((finsum_eq_single _ (Int.castRingHom ℂ) fun σ h => absurd (RingHom.ext_int _ _) h).trans ?_)).trans
        (zero_add 1)
    · exact congrArg (fun μ : Measure _ => (μ Set.univ).toReal) (e σ)
    · exact congrArg ENNReal.toReal (e' _)
end GlobalTheory.TautFlag
