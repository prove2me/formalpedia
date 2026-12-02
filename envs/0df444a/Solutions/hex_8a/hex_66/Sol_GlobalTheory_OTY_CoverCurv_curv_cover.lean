-- Prove2me | solution 1 for GlobalTheory.OTY.CoverCurv.curv_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:24:45.825656+00:00
-- url     : https://prove2.me/submissions/2bf5f11f-b194-41ec-8b78-24ee0d301b2e

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtWeightAddNsmulLargeOnCompactStatement
import Definitions.hex_d9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureLowerBoundOnCoverBalls
import Theorems.hex_16.hex_88.Thm_GlobalTheory_T_leviAt_weight_add_nsmul_large_on_compact
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.OTY GlobalTheory.OTY.CoverCurv
namespace GlobalTheory.OTY.CoverCurv
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (C : Cover A) (H G : La), (∀ i y, y ∈ (A.chart i).source → ∀ ξ : Fin n → ℂ, ξ ≠ 0 → 0 < A.leviAt i (A.ph H i) y ξ) → ∀ t : ℝ, ∃ k0 : ℕ, ∀ k ≥ k0, CurvGe C (G + k • H) t := by
  intro n Y _ _ _ _ _ ι La _ A C H G hH t
  have hk : ∀ a : Fin C.m, ∃ k0 : ℕ, ∀ k ≥ k0, ∀ v ∈ Metric.closedBall (C.c a) (C.r a),
      ∀ ξ : Fin n → ℂ, t * ∑ j, ‖ξ j‖ ^ 2 ≤
        A.leviAt (C.idx a) (A.ph (G + k • H) (C.idx a)) ((A.chart (C.idx a)).symm v) ξ :=
    fun a => GlobalTheory.T.leviAt_weight_add_nsmul_large_on_compact n Y ι La A H G hH (C.idx a) _ t
      (isCompact_closedBall (C.c a) (C.r a)) (C.sub a)
  choose k0 hk0 using hk
  refine ⟨Finset.univ.sup k0, fun k hk a v hv ξ => ?_⟩
  exact hk0 a k (le_trans (Finset.le_sup (Finset.mem_univ a)) hk) v
    (Metric.ball_subset_closedBall hv) ξ
end GlobalTheory.OTY.CoverCurv
