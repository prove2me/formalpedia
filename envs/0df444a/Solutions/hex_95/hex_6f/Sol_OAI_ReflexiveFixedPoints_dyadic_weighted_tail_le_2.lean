-- Prove2me | solution 2 for OAI.ReflexiveFixedPoints.dyadic_weighted_tail_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T17:21:03.477071+00:00
-- url     : https://prove2.me/submissions/2622eb4b-60fd-4946-b554-bacd02cd80f0

-- Generated from openai/math@1581d4c lean/OAI/Analysis/Nonexpansive/SwitchingScalar.lean:L103-L121
-- (upload_full_project.md Phase 4): solution for node OAI.ReflexiveFixedPoints.dyadic_weighted_tail_le. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_8c.hex_d5.Def_ReflexiveFixedPoints
import Definitions.hex_dc.hex_af.Def_OAI_Analysis_Nonexpansive_Model
import Definitions.hex_17.hex_72.Def_OAI_Analysis_Nonexpansive_Basic
import Definitions.hex_af.hex_35.Def_OAI_Analysis_Nonexpansive_WeakCompactness
import Definitions.hex_cd.hex_7a.Def_OAI_Analysis_Nonexpansive_ScalarNormalization
import Definitions.hex_ec.hex_c9.Def_OAI_Analysis_Nonexpansive_WeakMetric
import Definitions.hex_8c.hex_09.Def_OAI_Analysis_Nonexpansive_OrderedTree
import Definitions.hex_22.hex_f4.Def_OAI_Analysis_Nonexpansive_WeightedTree
import Definitions.hex_16.hex_83.Def_OAI_Analysis_Nonexpansive_TreeEvaluation
import Definitions.hex_af.hex_b2.Def_OAI_Analysis_Nonexpansive_TreeFrontier
import Definitions.hex_87.hex_28.Def_OAI_Analysis_Nonexpansive_PredictionCompact
import Definitions.hex_6b.hex_76.Def_OAI_Analysis_Nonexpansive_PredictionOutputs
import Definitions.hex_98.hex_c6.Def_OAI_Analysis_Nonexpansive_PrefixPredictionOutputs
import Definitions.hex_2b.hex_ac.Def_OAI_Analysis_Nonexpansive_TreeBudget
import Definitions.hex_87.hex_7f.Def_OAI_Analysis_Nonexpansive_Resolvents
import Definitions.hex_f6.hex_d6.Def_OAI_Analysis_Nonexpansive_GeneratedMaps
import Definitions.hex_61.hex_9b.Def_OAI_Analysis_Nonexpansive_TailMaps
import Definitions.hex_63.hex_8d.Def_OAI_Analysis_Nonexpansive_CandidateRecords
import Definitions.hex_2b.hex_6d.Def_OAI_Analysis_Nonexpansive_Diametral
import Definitions.hex_21.hex_6a.Def_OAI_Analysis_Nonexpansive_CompactDetector
import Definitions.hex_3b.hex_a6.Def_OAI_Analysis_Nonexpansive_CandidateThreshold
import Definitions.hex_44.hex_94.Def_OAI_Analysis_Nonexpansive_CandidatePreparation
import Definitions.hex_04.hex_d0.Def_OAI_Analysis_Nonexpansive_SequentialHistory
import Definitions.hex_7a.hex_b5.Def_OAI_Analysis_Nonexpansive_AdaptiveRun
import Definitions.hex_fc.hex_b8.Def_OAI_Analysis_Nonexpansive_AdaptiveConvexPrefix
import Definitions.hex_1a.hex_d6.Def_OAI_Analysis_Nonexpansive_AdaptiveSelection
import Definitions.hex_aa.hex_91.Def_OAI_Analysis_Nonexpansive_AdaptiveParentReturn
import Definitions.hex_b9.hex_29.Def_OAI_Analysis_Nonexpansive_WeakSelfMap
import Definitions.hex_fa.hex_5d.Def_OAI_Analysis_Nonexpansive_PointwiseWeakApproximation
import Definitions.hex_31.hex_91.Def_OAI_Analysis_Nonexpansive_CompactMapSemigroup
import Definitions.hex_f6.hex_65.Def_OAI_Analysis_Nonexpansive_TailMapSemigroup
import Definitions.hex_56.hex_b0.Def_OAI_Analysis_Nonexpansive_WeakNestedConvexHull
import Definitions.hex_b0.hex_80.Def_OAI_Analysis_Nonexpansive_Anchor
import Definitions.hex_f6.hex_9f.Def_OAI_Analysis_Nonexpansive_AnchorAdaptiveSelection
import Definitions.hex_6e.hex_64.Def_OAI_Analysis_Nonexpansive_CandidateSelection
import Definitions.hex_35.hex_db.Def_OAI_Analysis_Nonexpansive_OrderedGroupConcat
import Definitions.hex_ea.hex_a9.Def_OAI_Analysis_Nonexpansive_FrontierFromGroups
import Definitions.hex_e2.hex_c0.Def_OAI_Analysis_Nonexpansive_CandidateLevel
import Definitions.hex_7a.hex_b9.Def_OAI_Analysis_Nonexpansive_FrontierTower
import Definitions.hex_02.hex_a7.Def_OAI_Analysis_Nonexpansive_TerminalSequence
import Definitions.hex_8d.hex_ad.Def_OAI_Analysis_Nonexpansive_CandidateStages
import Definitions.hex_20.hex_17.Def_OAI_Analysis_Nonexpansive_GlobalCandidateOrdinals
import Definitions.hex_a7.hex_4e.Def_OAI_Analysis_Nonexpansive_CandidateLabels
import Definitions.hex_8a.hex_a5.Def_OAI_Analysis_Nonexpansive_ParentReturnHistory
import Definitions.hex_54.hex_44.Def_OAI_Analysis_Nonexpansive_FinitePrefixEmbedding
import Definitions.hex_18.hex_f2.Def_OAI_Analysis_Nonexpansive_ListRunPrefix
import Definitions.hex_6e.hex_a7.Def_OAI_Analysis_Nonexpansive_CandidateLevelHistory
import Definitions.hex_72.hex_c4.Def_OAI_Analysis_Nonexpansive_CandidateLedger
import Definitions.hex_17.hex_d2.Def_OAI_Analysis_Nonexpansive_CandidateLedgerJoin
import Definitions.hex_44.hex_c8.Def_OAI_Analysis_Nonexpansive_PrefixPredictionReindex
import Definitions.hex_1c.hex_1e.Def_OAI_Analysis_Nonexpansive_PredictionCutoff
import Definitions.hex_d2.hex_17.Def_OAI_Analysis_Nonexpansive_SubtreeEvaluation
import Definitions.hex_b8.hex_bb.Def_OAI_Analysis_Nonexpansive_SubtreeErrors

-- ---- from OAI.Analysis.Nonexpansive.SwitchingScalar ----
namespace OAI

/-!
# Scalar estimates for finite leaf switching

The first estimates telescope the actual scaled ancestor recurrence.  The
second estimates bound a finite dyadic tolerance tail, including an empty
tail.  These lemmas involve only real scalars and finite sums; the switching
construction supplies their hypotheses from its actual maps and weights.
-/

open scoped BigOperators

namespace ReflexiveFixedPoints

/-- Exact finite geometric sum for the dyadic tolerance coefficients. -/
theorem dyadic_sum_range (N : ℕ) :
    (∑ d ∈ Finset.range N, (1 / 2 : ℝ) ^ (d + 1)) = 1 - (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [pow_succ]
      ring

/-- Exact finite dyadic tail, including the endpoint term that is discarded
in the later upper bound. -/
theorem dyadic_sum_Ico (k N : ℕ) (hkN : k ≤ N) :
    (∑ d ∈ Finset.Ico k N, (1 / 2 : ℝ) ^ (d + 1)) =
      (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ N := by
  rw [Finset.sum_Ico_eq_sub _ hkN, dyadic_sum_range, dyadic_sum_range]
  ring

/-- A nonnegative decreasing budget schedule bounds every finite dyadic
tolerance tail.  No infinite series or limiting interchange is used. -/
theorem dyadic_weighted_tail_le (M : ℕ → ℝ)
    (hM_nonneg : ∀ d, 0 ≤ M d) (hM_anti : Antitone M)
    (k N : ℕ) (hkN : k ≤ N) :
    (∑ d ∈ Finset.Ico k N, (1 / 2 : ℝ) ^ (d + 1) * M d) ≤
      (1 / 2 : ℝ) ^ k * M k := by
  calc
    (∑ d ∈ Finset.Ico k N, (1 / 2 : ℝ) ^ (d + 1) * M d) ≤
        ∑ d ∈ Finset.Ico k N, (1 / 2 : ℝ) ^ (d + 1) * M k := by
      apply Finset.sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left (hM_anti (Finset.mem_Ico.mp hd).1)
        (pow_nonneg (by norm_num) _)
    _ = ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ N) * M k := by
      rw [← Finset.sum_mul, dyadic_sum_Ico k N hkN]
    _ ≤ (1 / 2 : ℝ) ^ k * M k := by
      apply mul_le_mul_of_nonneg_right _ (hM_nonneg k)
      exact sub_le_self _ (pow_nonneg (by norm_num) _)

end ReflexiveFixedPoints

end OAI

-- ---- platform node ----
open OAI OAI.ReflexiveFixedPoints
open scoped BigOperators


theorem solution : type_of% @_root_.OAI.ReflexiveFixedPoints.dyadic_weighted_tail_le := @_root_.OAI.ReflexiveFixedPoints.dyadic_weighted_tail_le
