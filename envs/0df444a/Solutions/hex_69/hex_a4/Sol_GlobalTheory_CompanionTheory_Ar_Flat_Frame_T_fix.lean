-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Frame.T_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:37:44.447319+00:00
-- url     : https://prove2.me/submissions/ca3a4a9c-cfee-40c5-96a3-a73559750145

import Mathlib
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_ac.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PInjective
import Definitions.hex_f0.hex_37.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSymplecticBasisLagrangianBetween
import Definitions.hex_45.hex_22.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SymplecticUnipotentShape
import Definitions.hex_50.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelOfRiemann
import Definitions.hex_2c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FromBlocksMapIntCastMemSymplecticGroup
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_0f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasis
import Theorems.hex_b9.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Frame_shift_mem
import Theorems.hex_1d.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Frame_expCover_shift
import Theorems.hex_48.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Frame_logCover_nonempty
import Theorems.hex_9d.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LogPeriodsModel_P_injective
import Theorems.hex_1f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Regular_logCover_nonempty_2f09675a86df


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix Metric GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.Frame
variable {n a g : ℕ} {Λ : Type} [AddCommGroup Λ]
namespace GlobalTheory.CompanionTheory.Ar.Flat.Frame
theorem _root_.solution (L : LogPeriods n a g Λ) (i : Fin a) (x : L.W) : L.T i x = x := by
  obtain ⟨w, hw⟩ := logCover_nonempty L.a_le
  apply GlobalTheory.CompanionTheory.Ar.Flat.LogPeriodsModel.P_injective L hw
  rw [← L.mono i w hw, ← L.s_eq x _ (shift_mem L.a_le i hw), expCover_shift, L.s_eq x w hw]
end GlobalTheory.CompanionTheory.Ar.Flat.Frame
