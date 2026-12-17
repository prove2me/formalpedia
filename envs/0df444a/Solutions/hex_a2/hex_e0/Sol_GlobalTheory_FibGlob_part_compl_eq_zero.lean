-- Prove2me | solution 1 for GlobalTheory.FibGlob.part_compl_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:38.274627+00:00
-- url     : https://prove2.me/submissions/b7fb69ca-3a27-4007-9721-9634a1fe3ea9

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaF
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalFibPowExplicit
import Definitions.hex_ad.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlas
import Definitions.hex_77.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneous
import Definitions.hex_a2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSlopeEventuallyEq
import Definitions.hex_e6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_C1FDetMetricEqChernOne
import Definitions.hex_f7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartitionAndAdditivity
import Definitions.hex_a4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLApply
import Definitions.hex_48.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprEqZeroOfCardNe
import Definitions.hex_bd.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasPullbackEqChartExpression
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackComplexFormsLinearMapComp
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernTensorAdd
import Definitions.hex_1d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernRealClosed
import Definitions.hex_d3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernRealClosed
import Definitions.hex_68.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointsMapHolomorphic
import Definitions.hex_68.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoGradedDeterminantIsometric
import Definitions.hex_dd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernOneEqNegDdcLogDet
import Definitions.hex_af.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteSymmetricMulDifference
import Definitions.hex_11.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensMulPullHeadL
import Definitions.hex_3d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLastMeasMeasurePreserving
import Definitions.hex_af.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullThird
import Theorems.hex_5e.hex_5c.Thm_GlobalTheory_FibGlob_part_eq_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_91.hex_01.Thm_GlobalTheory_CurveDens_part_eq_zero
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_ca.hex_2c.Thm_GlobalTheory_MixDens_part_eq_zero
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_8c.hex_63.Thm_GlobalTheory_ZH_WtPart_part_eq_zero
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_21.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cover
import Theorems.hex_ac.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_BabaiCovering_cover
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open Set Filter Topology MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.LocFub GlobalTheory.FibTriv GlobalTheory.FormPartition
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FibGlob
variable {M : Type} [TopologicalSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  (A : HolAtlas M n)
namespace GlobalTheory.FibGlob
theorem _root_.solution {α : A.Fld} (hα : A.IsForm α) (ε : ℤˣ) {K S : Set M} (hK : IsClosed K)
    (h0 : ∀ x : A.Pt, x.pt ∉ K → α x = 0)
    (hS : ∀ y ∈ S, y ∈ K → ∃ (j : A.ι) (T : Set M), MeasurableSet T ∧ T ∈ 𝓝[S] y ∧ T ⊆ (A.e j).source ∧
      volume (A.e j '' T) = 0) : A.part α ε S = 0 := by
  refine measure_null_of_locally_null S fun y hy => ?_
  by_cases hk : y ∈ K
  · obtain ⟨j, T, hT, h₁, h₂, h₃⟩ := hS y hy hk
    exact ⟨T, h₁, part_eq_zero A hα ε j hT h₂ (.inl h₃)⟩
  · obtain ⟨j, hj⟩ := A.cover y
    have ho : IsOpen ((A.e j).source ∩ Kᶜ) := (A.e j).open_source.inter hK.isOpen_compl
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ⟨hj, hk⟩),
      part_eq_zero A hα ε j ho.measurableSet inter_subset_left (.inr fun x hx => h0 x hx.2)⟩
end GlobalTheory.FibGlob
