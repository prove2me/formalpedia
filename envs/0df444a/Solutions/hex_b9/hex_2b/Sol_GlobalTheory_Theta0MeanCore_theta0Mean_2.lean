-- Prove2me | solution 2 for GlobalTheory.Theta0MeanCore.theta0Mean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:18:38.71491+00:00
-- url     : https://prove2.me/submissions/4d67ba43-861c-49a3-a362-1340706277b9

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_a0.hex_99.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ClassMeanPeriods
import Definitions.hex_43.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_EquidistributedConjugates
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JacobiThetaHalfCharacteristic
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ThetaConstantWeber
import Definitions.hex_cf.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodLatticeAgreement
import Definitions.hex_33.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPeriodLatticeIff
import Definitions.hex_06.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaZeroNorm
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateIdealLatticeDiscrOneHomotheticIdealStatement
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MeanLogCovolumeConjugateLatticesEqStatement
import Definitions.hex_95.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralThetaEtaTwelfthPowerConjugatesStatement
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaZeroMeanLogNormConjugatesOfWeber
import Theorems.hex_d6.hex_4f.Thm_GlobalTheory_Theta0MeanCore_core
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_2b.hex_e6.Thm_GlobalTheory_CurveAlgebraic_integral_j_and_algebraic_data
import Theorems.hex_8c.hex_b4.Thm_GlobalTheory_InducedType_restrict_K
import Theorems.hex_da.hex_0a.Thm_GlobalTheory_InducedType_sum_eq_trace
import Theorems.hex_25.hex_79.Thm_GlobalTheory_Theta0MeanCompare_bound_eq
import Theorems.hex_18.hex_3b.Thm_GlobalTheory_Theta0MeanCompare_kronBound_le
import Theorems.hex_ab.hex_9e.Thm_GlobalTheory_Theta0MeanProof_bound_le_half
import Theorems.hex_b9.hex_9e.Thm_GlobalTheory_Theta0MeanProof_core
import Theorems.hex_55.hex_83.Thm_GlobalTheory_Theta0MeanProof_half_le_log_v
import Theorems.hex_88.hex_04.Thm_GlobalTheory_Theta0MeanProof_lemA
import Theorems.hex_b6.hex_74.Thm_GlobalTheory_Theta0MeanProof_lemD
import Theorems.hex_fc.hex_92.Thm_GlobalTheory_Theta0MeanProof_log_area
import Theorems.hex_41.hex_7c.Thm_GlobalTheory_Theta0MeanProof_log_d_le
import Theorems.hex_aa.hex_d3.Thm_GlobalTheory_Theta0MeanProof_log_normSq
import Theorems.hex_99.hex_d7.Thm_GlobalTheory_Theta0MeanProof_sum_log_nonneg
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Theta0MeanCore
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.IndefiniteRowSideFullHecke
open scoped nonZeroDivisors
open GlobalTheory.Theta0MeanProof (lemA lemD log_normSq log_area sum_log_nonneg bound_le_half log_d_le half_le_log_v)
namespace GlobalTheory.Theta0MeanCore
theorem _root_.solution (hP : PeriodLatticeAgreement.LatticePeriodEta) (hW : ThetaConstantWeber.ThetaWeberStatement) :
    SignedLogMeans.Theta0Mean := by
  have hJ : ∀ D : D7, Formalism.MainNotions.GL3Theta.admJ D := fun D =>
    (GlobalTheory.CurveAlgebraic.integral_j_and_algebraic_data D ⟨GlobalTheory.InducedType.restrict_K D, GlobalTheory.InducedType.sum_eq_trace D⟩).1
  obtain ⟨C₀, hC₀, hth⟩ := lemD
  set C := max 0 (2 * Real.log C₀) with hCdef
  have hC0 : 0 ≤ C := le_max_left _ _
  refine ⟨⟨fun D cc δ M _ t hS => (core hP hW hC₀ hth D (hJ D) cc δ M t hS).1,
    fun D cc δ M _ t hS L hL => ?_, ⟨1 / 2, by norm_num, fun D cc δ M _ t hS L hL => ?_⟩⟩,
    ⟨C, hC0, fun D cc δ M _ t hS => ?_⟩, ⟨1 + 2 * C, by linarith, fun D cc δ M _ t hS L hL => ?_⟩⟩
  · have := (core hP hW hC₀ hth D (hJ D) cc δ M t hS).1
    rw [GlobalTheory.Theta0MeanCompare.bound_eq] at this
    exact this.trans (GlobalTheory.Theta0MeanCompare.kronBound_le D hL)
  · exact (core hP hW hC₀ hth D (hJ D) cc δ M t hS).1.trans (bound_le_half D hL)
  · obtain ⟨h1, h2⟩ := core hP hW hC₀ hth D (hJ D) cc δ M t hS
    linarith
  · obtain ⟨h1, h2⟩ := core hP hW hC₀ hth D (hJ D) cc δ M t hS
    have a1 := bound_le_half D hL
    have a2 := log_d_le D hL
    have a3 : 1 / 2 ≤ L := by have := half_le_log_v D; have := abs_nonneg (logDerivativeAtOne D); linarith
    have a4 : C ≤ 2 * C * L := by nlinarith
    linarith
end GlobalTheory.Theta0MeanCore
