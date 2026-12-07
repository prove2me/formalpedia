-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.Free.Aniso.summable_mul_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:14:04.763712+00:00
-- url     : https://prove2.me/submissions/60fa7f89-6913-4a01-a444-b9421692f614

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_a6.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTamagawaMeasureNormalization
import Definitions.hex_dd.hex_15.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureAddRankOneBlock
import Definitions.hex_b9.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureExtensionByScalarStatement
import Definitions.hex_d2.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilProductOfLocalIdentitiesStatement
import Definitions.hex_f9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalVolumeUnramifiedAlmostAllStatement
import Definitions.hex_53.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarExtensionFibreMeasureStatement
import Definitions.hex_59.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarExtensionFibreIntegralStatement
import Definitions.hex_ee.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeExtendByScalarBlock
import Theorems.hex_c6.hex_1b.Thm_CompanionTheory_SWFin_le
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_ef.hex_1f.Thm_GlobalTheory_Cont_IsExtAt_eventually
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_79.hex_3a.Thm_PI_VolStabSW_HasDens_add
import Theorems.hex_6c.hex_e2.Thm_PI_VolStabSW_HasDens_le
import Theorems.hex_73.hex_db.Thm_PI_VolStabS_HasDens_add
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.Aniso
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free.Aniso
theorem _root_.solution {ι : Type} {x y : ι → ℝ} (hx : Summable fun i => |x i - 1|)
    (hy : Summable fun i => |y i - 1|) : Summable fun i => |x i * y i - 1| := by
  have ht : ∀ᶠ i in Filter.cofinite, |y i - 1| < 1 := by
    have := hy.tendsto_cofinite_zero
    exact this.eventually (gt_mem_nhds one_pos)
  refine Summable.of_norm_bounded_eventually (g := fun i => 2 * |x i - 1| + |y i - 1|)
    ((hx.mul_left 2).add hy) ?_
  filter_upwards [ht] with i hi
  have e : x i * y i - 1 = (x i - 1) * (y i - 1) + (x i - 1) + (y i - 1) := by ring
  rw [Real.norm_eq_abs, abs_abs, e]
  have h1 : |(x i - 1) * (y i - 1)| ≤ |x i - 1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hi.le
  calc _ ≤ |(x i - 1) * (y i - 1) + (x i - 1)| + |y i - 1| := abs_add_le _ _
    _ ≤ |(x i - 1) * (y i - 1)| + |x i - 1| + |y i - 1| := by gcongr; exact abs_add_le _ _
    _ ≤ 2 * |x i - 1| + |y i - 1| := by linarith
end GlobalTheory.CompanionTheory.WeilSiegel.Free.Aniso
