-- Prove2me | solution 1 for OnlineSteinitz.Reduction.signing_to_ordering_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:34:22.213421+00:00
-- url     : https://prove2.me/submissions/b47c3bc8-9c7e-4d95-baa0-a017fb2c90bc

import Theorems.hex_3e.hex_38.Thm_OnlineSteinitz_Reduction_router_placement
import Theorems.hex_25.hex_de.Thm_OnlineSteinitz_Reduction_router_causality
import Theorems.hex_81.hex_55.Thm_OnlineSteinitz_Reduction_router_completion
import Theorems.hex_af.hex_54.Thm_OnlineSteinitz_Reduction_router_history_facts
import Theorems.hex_e0.hex_07.Thm_OnlineSteinitz_Reduction_adaptive_realization
import Theorems.hex_41.hex_22.Thm_OnlineSteinitz_Reduction_pathwise_prefix_bound
import Theorems.hex_ce.hex_cf.Thm_OnlineSteinitz_Reduction_fixed_stream_union_bound
import Theorems.hex_0b.hex_f5.Thm_OnlineSteinitz_Reduction_subgaussian_prefix_bound

open MeasureTheory
open scoped BigOperators
open OnlineSteinitz.Reduction

theorem solution : ∃ C : ℝ, 0 < C ∧
    (∀ T : ℕ, 0 < T →
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (Ω : Type) [MeasurableSpace Ω] (rules : Node T → Signer E Ω)
        (ω : Node T → Ω),
      (∀ xs : List E, xs.length ≤ T →
        let r := execute rules ω xs
        r.placed.map Prod.snd = xs ∧
        (r.placed.map Prod.fst).Nodup ∧
        (∀ p ∈ r.placed, p.1 < T)) ∧
      (∀ (xs ys : List E) (n : ℕ), n ≤ xs.length →
        (execute rules ω xs).placed.take n = (execute rules ω (xs.take n)).placed ∧
        (xs.take n = ys.take n →
          (execute rules ω (xs.take n)).placed = (execute rules ω (ys.take n)).placed)) ∧
      (∀ v : Fin T → E,
        let r := execute rules ω (List.ofFn v)
        (∃ π : Equiv.Perm (Fin T), ∀ j : Fin T,
          output r j.val = v (π j) ∧
          (r.placed[(π j).val]?).map Prod.fst = some j.val) ∧
        (∀ u ∈ internalNodes T,
          (r.localHistory u).length = u.2.val ∧
          leftCount (r.localHistory u) = leftSize u.2.val ∧
          splitError (output r) u = localError u.2.val (r.localHistory u))) ∧
      (∀ (v : Fin T → E), (∀ i, ‖v i‖ ≤ 1) → ∀ V W : ℕ → ℝ,
        (∀ u ∈ internalNodes T,
          terminalGood V W u.2.val
            (proposedHistory ((execute rules ω (List.ofFn v)).localHistory u))) →
        prefixGood V W (execute rules ω (List.ofFn v))) ∧
      (∀ V W : ℕ → ℝ,
        (∀ u ∈ internalNodes T, ∀ x : Fin u.2.val → E,
          (∀ i, ‖x i‖ ≤ 1) →
          terminalGood V W u.2.val (signHistory (rules u) (ω u) (List.ofFn x))) →
        ∀ adversary : ℕ → List (ℕ × E) → E,
          (∀ t h, t < T → ‖adversary t h‖ ≤ 1) →
          prefixGood V W (adaptiveExecute rules ω adversary)) ∧
      (∀ (μ : Node T → Measure Ω) [∀ u, IsProbabilityMeasure (μ u)],
        (∀ u ∈ internalNodes T, MeasurableSigner (rules u)) → ∀ V W p : ℕ → ℝ,
        (∀ u ∈ internalNodes T, ∀ x : Fin u.2.val → E,
          (∀ i, ‖x i‖ ≤ 1) →
          ENNReal.ofReal (1 - p u.2.val) ≤
            (μ u) {η | terminalGood V W u.2.val (signHistory (rules u) η (List.ofFn x))}) →
        ∀ v : Fin T → E, (∀ i, ‖v i‖ ≤ 1) →
          ENNReal.ofReal (1 - ∑ u ∈ internalNodes T, p u.2.val) ≤
            (tapeLaw μ) {η | prefixGood V W (execute rules η (List.ofFn v))}) ∧
      (∀ v : Fin T → E, (∑ i, v i) = 0 → ∀ k : ℕ, k ≤ T →
        residual T (output (execute rules ω (List.ofFn v))) k =
          ∑ j ∈ Finset.range k, output (execute rules ω (List.ofFn v)) j)) ∧
    (∀ (T d : ℕ), 0 < T → 0 < d →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Node T → Measure Ω)
        [∀ u, IsProbabilityMeasure (μ u)]
        (r : Node T → Signer (Vec (d + 1)) Ω),
      (∀ u ∈ internalNodes T, MeasurableSigner (r u)) → ∀ sigma : ℝ, 1 ≤ sigma →
      (∀ u ∈ internalNodes T, HasScale (μ u) u.2.val (r u) sigma) →
      ∀ v : Fin T → Vec d, (∀ i, ‖v i‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ < 1 →
        ENNReal.ofReal (1 - δ) ≤
          (tapeLaw μ) {ω | maxResidual (euclideanRun r v ω) ≤
            C * sigma * (Real.log T + Real.sqrt (Real.log T * (d + Real.log (1 / δ))))}) := by
  obtain ⟨C, hC, hII⟩ := subgaussian_prefix_bound
  refine ⟨C, hC, ?_, hII⟩
  intro T hT E _ _ Ω _ rules ω
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro xs hxs
    exact router_placement rules ω xs hxs
  · intro xs ys n hn
    exact router_causality rules ω xs ys n hn
  · intro v
    exact router_completion hT rules ω v
  · intro v hv V W hloc
    exact pathwise_prefix_bound hT rules ω v hv V W hloc
  · intro V W hloc adversary hadv
    obtain ⟨v, hv, hexe⟩ := adaptive_realization rules ω adversary
    rw [hexe]
    have hvb : ∀ i, ‖v i‖ ≤ 1 := by
      intro i
      obtain ⟨h, hh⟩ := hv i
      rw [hh]
      exact hadv _ _ i.isLt
    apply pathwise_prefix_bound hT rules ω v hvb V W
    intro u hu
    obtain ⟨hprop, -, hsub⟩ := router_history_facts rules ω (List.ofFn v) u hu
    have hlen := ((router_completion hT rules ω v).2 u hu).1
    rw [hprop]
    have key : ∀ (l : List E) (n : ℕ), l.length = n → l.Sublist (List.ofFn v) →
        ∃ x : Fin n → E, List.ofFn x = l ∧ ∀ i, ‖x i‖ ≤ 1 := by
      intro l n hl hls
      subst hl
      refine ⟨l.get, List.ofFn_get l, ?_⟩
      intro i
      have hmem : l.get i ∈ List.ofFn v := hls.subset (List.get_mem l i)
      rw [List.mem_ofFn] at hmem
      obtain ⟨j, hj⟩ := hmem
      rw [← hj]
      exact hvb j
    obtain ⟨x, hx, hxb⟩ := key _ u.2.val (by simp [hlen]) hsub
    rw [← hx]
    exact hloc u hu x hxb
  · intro μ _ hr V W p hloc v hv
    exact fixed_stream_union_bound hT rules μ hr V W p hloc v hv
  · intro v hv0 k _
    obtain ⟨π, hπ⟩ := (router_completion hT rules ω v).1
    have htot : ∑ j ∈ Finset.range T, output (execute rules ω (List.ofFn v)) j = 0 := by
      rw [Finset.sum_range]
      calc ∑ j : Fin T, output (execute rules ω (List.ofFn v)) j.val
          = ∑ j : Fin T, v (π j) := Finset.sum_congr rfl (fun j _ => (hπ j).1)
        _ = ∑ i, v i := Equiv.sum_comp π v
        _ = 0 := hv0
    unfold OnlineSteinitz.Reduction.residual
    rw [htot, smul_zero, sub_zero]
