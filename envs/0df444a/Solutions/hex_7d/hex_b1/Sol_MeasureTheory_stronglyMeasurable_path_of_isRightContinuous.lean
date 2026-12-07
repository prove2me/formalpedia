-- Prove2me | solution 1 for MeasureTheory.stronglyMeasurable_path_of_isRightContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:35:14.87163+00:00
-- url     : https://prove2.me/submissions/6104a48f-5185-4531-a8b7-78163c99f788

import Batteries.Tactic.OpenPrivate
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.Probability.Process.Adapted
import Theorems.hex_12.hex_ef.Thm_MeasureTheory_nhdsWithin_inter_Ioi_neBot


  
                                                     
                                                                   
                     
  

open Filter Function Set TopologicalSpace
open scoped Topology

open MeasureTheory
open private pathApprox pathApprox_apply_of_isLeast from Definitions.hex_54.hex_a8.Def_BrownianMotion_Auxiliary_StronglyMeasurablePath_F000

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] {X : ι → Ω → E}
theorem solution
    (hX : ∀ i, StronglyMeasurable (X i)) (hX_cont : ∀ ω, IsRightContinuous (X · ω)) :
    StronglyMeasurable (fun ω ↦ (X · ω)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  borelize E
  have hX_meas i : Measurable (X i) := (hX i).measurable
                                                                                           
                                                                                   
  obtain ⟨d, hd_count, hd_dense⟩ := exists_countable_dense ι
  let D : Set ι := d ∪ {x : ι | 𝓝[>] x = ⊥}
  have hD_count : D.Countable := hd_count.union countable_setOfPred_isolated_right
  have hD_ne i (hi : i ∉ D) : (𝓝[>] i).NeBot := ⟨fun h ↦ hi (Set.mem_union_right _ h)⟩
  let q : ℕ → ι := enumerateCountable hD_count (Classical.arbitrary ι)
  have hDq : D ⊆ Set.range q := subset_range_enumerate hD_count _
  let times : ℕ → Finset ι := fun n ↦ (Finset.range n).image q
  have hq_mem k n (hkn : k < n) : q k ∈ times n := by
    simp only [times, Finset.mem_image, Finset.mem_range]
    exact ⟨k, hkn, rfl⟩
                                                                                          
  obtain ⟨c, hc_count, hc⟩ : IsSeparable (⋃ t : D, Set.range (X t)) := by
    have : Countable D := hD_count.to_subtype
    exact IsSeparable.iUnion fun t ↦ (hX t).isSeparable_range
  let e : ℕ → E := enumerateCountable hc_count 0
  have hce : c ⊆ Set.range e := subset_range_enumerate hc_count _
  have hD_val t (ht : t ∈ D) ω : X t ω ∈ closure (Set.range e) :=
    closure_mono hce (hc (Set.mem_iUnion.2 ⟨⟨t, ht⟩, ⟨ω, rfl⟩⟩))
                                                                                               
                                                                                            
  have hXmem i ω : X i ω ∈ closure (Set.range e) := by
    by_cases hi : i ∈ D
    · exact hD_val i hi ω
    · have : (𝓝[d ∩ Ioi i] i).NeBot := nhdsWithin_inter_Ioi_neBot hd_dense (hD_ne i hi)
      have h1 : Tendsto (X · ω) (𝓝[d ∩ Set.Ioi i] i) (𝓝 (X i ω)) :=
        (hX_cont ω i).mono_left (nhdsWithin_mono i Set.inter_subset_right)
      refine isClosed_closure.mem_of_tendsto h1 ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using
        hD_val t (Set.mem_union_left _ ht.1) ω
                                        
  refine ⟨fun n ↦ pathApprox X hX_meas e (times n) n, fun ω ↦ ?_⟩
  rw [tendsto_pi_nhds]
  intro i
  rw [EMetric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
                                    
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := EMetric.mem_closure_iff.1 (hXmem i ω) (ε / 3) hε3
                                                                                         
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, ∀ n ≥ N₀, ∃ t₀ ∈ times n, i ≤ t₀ ∧
      (∀ w ∈ times n, i ≤ w → t₀ ≤ w) ∧ edist (X t₀ ω) (X i ω) < ε / 3 := by
    by_cases hi : i ∈ D
    ·                                                                      
      obtain ⟨ki, hki⟩ := hDq hi
      exact ⟨ki + 1, fun n hn ↦ ⟨i, hki ▸ hq_mem ki n hn, le_rfl, fun _ _ hw ↦ hw,
        by simpa using hε3⟩⟩
    ·                                                                  
      have : (𝓝[>] i).NeBot := hD_ne i hi
      obtain ⟨u', hu'⟩ : ∃ u, i < u :=
        Filter.nonempty_of_mem (self_mem_nhdsWithin (a := i) (s := Set.Ioi i))
      obtain ⟨u, hiu, hu⟩ :
          ∃ u, u ∈ Ioi i ∧ Ioo i u ⊆ (X · ω) ⁻¹' Metric.eball (X i ω) (ε / 3) :=
        (mem_nhdsGT_iff_exists_Ioo_subset' hu').mp
          ((hX_cont ω i) (Metric.eball_mem_nhds (X i ω) hε3))
      have hIoo : (Set.Ioo i u).Nonempty := Filter.nonempty_of_mem (Ioo_mem_nhdsGT hiu)
      obtain ⟨v, hvo, hvd⟩ : ∃ v, v ∈ Ioo i u ∧ v ∈ d :=
        hd_dense.inter_open_nonempty (Set.Ioo i u) isOpen_Ioo hIoo
      obtain ⟨kv, hkv⟩ : ∃ n, q n = v := hDq (Set.mem_union_left _ hvd)
      have hiv : i < q kv := by grind
      have hvu : q kv < u := by grind
      refine ⟨kv + 1, fun n hn ↦ ?_⟩
      let T : Finset ι := {t ∈ times n | i ≤ t}
      have hTne : T.Nonempty := ⟨q kv, Finset.mem_filter.2 ⟨hq_mem kv n hn, hiv.le⟩⟩
      have hit₀ : i ≤ T.min' hTne := (Finset.mem_filter.1 (T.min'_mem hTne)).2
      have ht₀u : T.min' hTne < u :=
        (T.min'_le _ (Finset.mem_filter.2 ⟨hq_mem kv n hn, hiv.le⟩)).trans_lt hvu
      refine ⟨T.min' hTne, (Finset.mem_filter.1 (T.min'_mem hTne)).1, hit₀,
        fun w hw hiw ↦ T.min'_le w (Finset.mem_filter.2 ⟨hw, hiw⟩), ?_⟩
      rcases hit₀.lt_or_eq with h | h
      · exact Metric.mem_eball.1 (hu ⟨h, ht₀u⟩)
      · simpa [h] using hε3
  refine ⟨max k N₀, fun n hn ↦ ?_⟩
  obtain ⟨t₀, ht₀s, hit₀, hmin, hclose⟩ := hN₀ n ((le_max_right _ _).trans hn)
  rw [pathApprox_apply_of_isLeast hX_meas ht₀s hit₀ hmin]
  calc edist (SimpleFunc.nearestPt e n (X t₀ ω)) (X i ω)
  _ ≤ edist (SimpleFunc.nearestPt e n (X t₀ ω)) (X t₀ ω) + edist (X t₀ ω) (X i ω) :=
      edist_triangle _ _ _
  _ ≤ edist (e k) (X t₀ ω) + edist (X t₀ ω) (X i ω) := by
      gcongr
      exact SimpleFunc.edist_nearestPt_le e _ (by grind)
  _ ≤ edist (e k) (X i ω) + edist (X i ω) (X t₀ ω) + edist (X t₀ ω) (X i ω) := by
      gcongr
      exact edist_triangle _ _ _
  _ < ε / 3 + ε / 3 + ε / 3 := by rw [edist_comm (X i ω), edist_comm (e k)]; gcongr
  _ = ε := by norm_num
