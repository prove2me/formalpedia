-- Prove2me | solution 1 for OAI.ReflexiveFixedPoints.finite_weighted_deficit
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T17:37:05.685955+00:00
-- url     : https://prove2.me/submissions/b59eca3f-2959-4eeb-ab85-79fb0b9f0259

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
import Definitions.hex_df.hex_e1.Def_OAI_Analysis_Nonexpansive_BlockBefore
import Definitions.hex_bf.hex_d3.Def_OAI_Analysis_Nonexpansive_SwitchingStates
import Definitions.hex_34.hex_2b.Def_OAI_Analysis_Nonexpansive_OrderedTreeIntervals
import Definitions.hex_95.hex_05.Def_OAI_Analysis_Nonexpansive_SwitchingBlocks
import Definitions.hex_9a.hex_46.Def_OAI_Analysis_Nonexpansive_TransmittedSubtreeErrors
import Definitions.hex_2a.hex_40.Def_OAI_Analysis_Nonexpansive_BlockEstimates
import Definitions.hex_a8.hex_b1.Def_OAI_Analysis_Nonexpansive_LedgerPredictionLimits
import Definitions.hex_b9.hex_b3.Def_OAI_Analysis_Nonexpansive_CandidatePredictions
import Definitions.hex_ed.hex_01.Def_OAI_Analysis_Nonexpansive_CandidateAncestors
import Definitions.hex_cb.hex_38.Def_OAI_Analysis_Nonexpansive_CandidateDetectors
import Definitions.hex_c5.hex_e0.Def_OAI_Analysis_Nonexpansive_TreeTolerance
import Definitions.hex_76.hex_89.Def_OAI_Analysis_Nonexpansive_CandidateTolerance
import Definitions.hex_85.hex_28.Def_OAI_Analysis_Nonexpansive_CandidateTreeTolerance
import Definitions.hex_bb.hex_fd.Def_OAI_Analysis_Nonexpansive_SwitchingTreeData
import Definitions.hex_bd.hex_40.Def_OAI_Analysis_Nonexpansive_TreeProducer
import Definitions.hex_d3.hex_83.Def_OAI_Analysis_Nonexpansive_WeightedDeficit

open OAI OAI.ReflexiveFixedPoints
open scoped BigOperators
theorem solution
    {V S : Type*} [Fintype V] [Fintype S]
    (R : V → S → Prop) [DecidableRel R]
    (w : S → ℝ) (e : V → ℝ) (a : V → S → ℝ)
    (hw : ∀ s, 0 ≤ w s)
    (hw_sum : (∑ s, w s) = 1)
    (ha : ∀ v s, R v s → a v s ≤ 1)
    (hrow : ∀ v,
      (∑ s, if R v s then w s * (1 - a v s) else 0) ≤ 5 * e v)
    (he_sum : (∑ v, e v) ≤ (1 : ℝ) / 128) :
    (∑ s, w s * pathDeficit R a s) ≤ (5 : ℝ) / 128 ∧
      badLeafMass R w a ≤ (5 : ℝ) / 64 ∧
      ∃ s, 0 < w s ∧ ∀ v, R v s → (1 : ℝ) / 2 < a v s := by
  classical
  have hterm : ∀ v s, 0 ≤ (if R v s then 1 - a v s else 0) := by
    intro v s; split_ifs with h
    · linarith [ha v s h]
    · exact le_refl 0
  have hpd : ∀ s, 0 ≤ pathDeficit R a s := fun s => Finset.sum_nonneg (fun v _ => hterm v s)
  have h1 : (∑ s, w s * pathDeficit R a s) ≤ (5 : ℝ) / 128 := by
    have : (∑ s, w s * pathDeficit R a s) = ∑ v, ∑ s, (if R v s then w s * (1 - a v s) else 0) := by
      unfold pathDeficit
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun s _ => ?_))
      split_ifs <;> simp
    rw [this]
    calc (∑ v, ∑ s, (if R v s then w s * (1 - a v s) else 0)) ≤ ∑ v, 5 * e v :=
          Finset.sum_le_sum (fun v _ => hrow v)
      _ = 5 * ∑ v, e v := by rw [Finset.mul_sum]
      _ ≤ 5 * (1 / 128) := by linarith
      _ = 5 / 128 := by norm_num
  have hbad : ∀ s, IsBadLeaf R a s → (1 : ℝ) / 2 ≤ pathDeficit R a s := by
    rintro s ⟨v, hv, hav⟩
    unfold pathDeficit
    calc (1 : ℝ) / 2 ≤ (if R v s then 1 - a v s else 0) := by rw [if_pos hv]; linarith
      _ ≤ ∑ v, (if R v s then 1 - a v s else 0) :=
          Finset.single_le_sum (f := fun v => if R v s then 1 - a v s else 0)
            (fun v _ => hterm v s) (Finset.mem_univ v)
  have h2 : badLeafMass R w a ≤ (5 : ℝ) / 64 := by
    unfold badLeafMass
    calc (∑ s, if IsBadLeaf R a s then w s else 0) ≤ ∑ s, 2 * (w s * pathDeficit R a s) := by
          refine Finset.sum_le_sum (fun s _ => ?_)
          split_ifs with h
          · have := hbad s h
            nlinarith [hw s]
          · have := hpd s; have := hw s; positivity
      _ = 2 * ∑ s, w s * pathDeficit R a s := by rw [Finset.mul_sum]
      _ ≤ 2 * (5 / 128) := by linarith
      _ = 5 / 64 := by norm_num
  refine ⟨h1, h2, ?_⟩
  by_contra hcon
  push_neg at hcon
  have : (1 : ℝ) ≤ badLeafMass R w a := by
    unfold badLeafMass
    rw [← hw_sum]
    refine Finset.sum_le_sum (fun s _ => ?_)
    rcases (hw s).lt_or_eq with hpos | hzero
    · obtain ⟨v, hv, hav⟩ := hcon s hpos
      rw [if_pos ⟨v, hv, hav⟩]
    · rw [← hzero]; split_ifs <;> simp
  linarith
