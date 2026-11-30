-- Prove2me | solution 1 for OAI.ReflexiveFixedPoints.TreeEvaluation.subtreeOutput_const_scaled_norm_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T17:38:28.448882+00:00
-- url     : https://prove2.me/submissions/b2c352a0-140e-4def-b834-3830d0a9081a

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

open OAI OAI.ReflexiveFixedPoints OAI.ReflexiveFixedPoints.TreeEvaluation
open scoped BigOperators
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {T : OrderedTree} {W : WeightedTree T} {K : Set X}
variable (E : TreeEvaluation W K)
theorem rfp_pw_nonneg (W : WeightedTree T) (k : ℕ) (v : T.Node k) : 0 ≤ W.pathWeight k v := by
  induction k with
  | zero => simp
  | succ k ih => rw [WeightedTree.pathWeight_succ]; exact mul_nonneg (ih _) (W.weight_nonneg k v)

theorem rfp_avg_le (k : ℕ) (H H' : T.Node (k + 1) → K)
    (p : T.Node k) :
    ‖(E.childAverage k H p : X) - E.childAverage k H' p‖ ≤
      ∑ c ∈ Finset.univ.filter (fun c => T.parent k c = p),
        W.weight k c * ‖(H c : X) - H' c‖ := by
  rw [childAverage_val, childAverage_val, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun c _ => ?_)))
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (W.weight_pos k c)]

theorem rfp_map_le (k : ℕ) (v : T.Node k) (a b : K) :
    ‖(E.map k v a : X) - E.map k v b‖ ≤ ‖(a : X) - b‖ := by
  have := (E.nonexpansive k v).dist_le_mul a b
  simpa [Subtype.dist_eq, dist_eq_norm] using this

theorem rfp_eval_le (k : ℕ) : ∀ (H H' : T.Node k → K),
    ‖(E.evaluate k H : X) - E.evaluate k H'‖ ≤
      ∑ v, W.pathWeight k v * ‖(H v : X) - H' v‖ := by
  induction k with
  | zero =>
    intro H H'
    simp only [evaluate_zero, WeightedTree.pathWeight_zero, one_mul]
    exact Finset.single_le_sum (f := fun v => ‖(H v : X) - H' v‖)
      (fun v _ => norm_nonneg _) (Finset.mem_univ _)
  | succ k ih =>
    intro H H'
    rw [evaluate_succ, evaluate_succ]
    refine (ih _ _).trans ?_
    calc ∑ p, W.pathWeight k p * ‖(E.collapse k H p : X) - E.collapse k H' p‖
        ≤ ∑ p, W.pathWeight k p * ∑ c ∈ Finset.univ.filter (fun c => T.parent k c = p),
            W.weight k c * ‖(H c : X) - H' c‖ := by
          refine Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left ?_ ?_)
          · exact (rfp_map_le E k p _ _).trans (rfp_avg_le E k H H' p)
          · exact rfp_pw_nonneg W k p
      _ = ∑ c, W.pathWeight (k + 1) c * ‖(H c : X) - H' c‖ := by
          rw [← Finset.sum_fiberwise Finset.univ (T.parent k)
            (fun c => W.pathWeight (k + 1) c * ‖(H c : X) - H' c‖)]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun c hc => ?_)
          rw [WeightedTree.pathWeight_succ, (Finset.mem_filter.mp hc).2]; ring

theorem rfp_sum_desc_children {k n : ℕ} (h : k ≤ n)
    (v : T.Node k) (f : T.Node (n + 1) → ℝ) :
    (∑ p ∈ T.descendants h v, W.pathWeight n p *
      (∑ c ∈ Finset.univ.filter (fun c => T.parent n c = p), W.weight n c * f c)) =
      ∑ c ∈ T.descendants (Nat.le_succ_of_le h) v, W.pathWeight (n + 1) c * f c := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := T.descendants (Nat.le_succ_of_le h) v)
    (t := T.descendants h v) (g := T.parent n)]
  · refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.mul_sum]
    have hs : (T.descendants (Nat.le_succ_of_le h) v).filter (fun c => T.parent n c = p) =
        Finset.univ.filter (fun c => T.parent n c = p) := by
      ext c
      simp only [Finset.mem_filter, OrderedTree.mem_descendants, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro hc
        refine ⟨?_, hc⟩
        rw [T.ancestorLE_step h]
        simp only [Function.comp_apply, hc]
        exact (OrderedTree.mem_descendants _ _ _ _).1 hp
    rw [hs]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    rw [WeightedTree.pathWeight_succ, (Finset.mem_filter.mp hc).2]; ring
  · intro c hc
    rw [OrderedTree.mem_descendants] at hc ⊢
    rw [T.ancestorLE_step h] at hc
    exact hc

theorem rfp_sub_congr {i j : ℕ} (h : i ≤ j) :
    ∀ (H H' : T.Node j → K) (v : T.Node i),
      (∀ s, T.ancestorLE h s = v → H s = H' s) →
      E.subtreeOutput h H v = E.subtreeOutput h H' v := by
  induction h using Nat.leRec with
  | refl =>
    intro H H' v hv
    simp only [subtreeOutput_refl_apply]
    exact hv v (by simp)
  | @le_succ_of_le j h ih =>
    intro H H' v hv
    rw [E.subtreeOutput_step h, E.subtreeOutput_step h]
    apply ih
    intro s hs
    simp only [collapse]
    congr 1
    apply Subtype.ext
    simp only [childAverage_val]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    rw [hv c (by rw [T.ancestorLE_step h]; simp [(Finset.mem_filter.mp hc).2, hs])]

theorem rfp_sub_scaled {k N : ℕ} (h : k ≤ N) :
    ∀ (H H' : T.Node N → K) (v : T.Node k),
      W.pathWeight k v *
          ‖(E.subtreeOutput h H v : X) - E.subtreeOutput h H' v‖ ≤
        ∑ s ∈ T.descendants h v, W.pathWeight N s * ‖(H s : X) - H' s‖ := by
  induction h using Nat.leRec with
  | refl =>
    intro H H' v
    simp only [subtreeOutput_refl_apply]
    rw [Finset.sum_eq_single v]
    · intro b hb hbv
      simp at hb; exact absurd hb hbv
    · intro hv; simp at hv
  | @le_succ_of_le j h ih =>
    intro H H' v
    rw [E.subtreeOutput_step h, E.subtreeOutput_step h]
    refine (ih _ _ v).trans ?_
    rw [← rfp_sum_desc_children h v]
    refine Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left ?_ (rfp_pw_nonneg W j p))
    exact (rfp_map_le E j p _ _).trans (rfp_avg_le E j H H' p)

theorem solution {k N : ℕ} (h : k ≤ N)
    (b : K) (v : T.Node k) :
    W.pathWeight k v * ‖(E.subtreeOutput h (fun _ => b) v : X) - b‖ ≤
      E.internalDescendantDefect N b v := by
  induction h using Nat.leRec with
  | refl =>
    simp only [subtreeOutput_refl_apply, sub_self, norm_zero, mul_zero, internalDescendantDefect_self]
    exact le_refl 0
  | @le_succ_of_le N h ih =>
    rw [E.subtreeOutput_step h]
    have hcol : E.collapse N (fun _ => b) = fun p => E.map N p b := by
      funext p; simp only [collapse, childAverage_const]
    rw [hcol]
    have h1 := rfp_sub_scaled E h (fun p => E.map N p b) (fun _ => b) v
    have hdef : E.internalDescendantDefect (N + 1) b v = E.internalDescendantDefect N b v +
        ∑ s ∈ T.descendants h v, W.pathWeight N s * ‖(E.map N s b : X) - b‖ := by
      unfold internalDescendantDefect
      rw [Finset.sum_range_succ]
      congr 1
      simp only [descendantLevelDefect, dif_pos h]
    rw [hdef]
    have hw := rfp_pw_nonneg W k v
    calc W.pathWeight k v * ‖(E.subtreeOutput h (fun p => E.map N p b) v : X) - b‖
        ≤ W.pathWeight k v * (‖(E.subtreeOutput h (fun p => E.map N p b) v : X) -
            E.subtreeOutput h (fun _ => b) v‖ + ‖(E.subtreeOutput h (fun _ => b) v : X) - b‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) hw
      _ ≤ _ := by rw [mul_add]; linarith
