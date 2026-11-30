-- Prove2me | solution 1 for BramsonQueueing.Fluid.Aux.pathwise_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:44:09.32314+00:00
-- url     : https://prove2.me/submissions/49a1c06b-e96f-4723-ba6e-9f7941d44fc5

import Definitions.hex_c6.hex_55.Def_BramsonQueueing_Fluid_FluidLimits

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open BramsonQueueing.Fluid

namespace BQ3_PB

lemma sum_dite_sub {K : ℕ} (E : Finset (Fin K)) (f : {k : Fin K // k ∈ E} → ℕ) :
    (∑ k : Fin K, if h : k ∈ E then f ⟨k, h⟩ else 0) = ∑ k : {k : Fin K // k ∈ E}, f k := by
  rw [Finset.sum_dite]
  simp only [Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun a _ => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩) (by simp) ?_ ?_ (by simp)
  · intro a _ b _ h; simpa using h
  · intro b _; exact ⟨⟨b.1, by simp [b.2]⟩, by simp, rfl⟩

lemma length_eq_sum {K : ℕ} {α : Type*} (l : List (Fin K × α)) :
    l.length = ∑ k : Fin K, (l.filter (fun a => a.1 = k)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.length_cons]
    rw [ih]
    have : ∀ k : Fin K, ((if decide (a.1 = k) = true then a :: List.filter (fun a => decide (a.1 = k)) l else List.filter (fun a => decide (a.1 = k)) l).length)
        = (l.filter (fun a => decide (a.1 = k))).length + if a.1 = k then 1 else 0 := by
      intro k; by_cases h : a.1 = k <;> simp [h]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma routing_sum_le {K J : ℕ} {d : NetworkData K J} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (p : PrimitiveTriple d Ω μ) (l : Fin K) (m : ℕ) (ω : Ω) :
    ∑ k, routingCount p l k m ω ≤ m := by
  unfold routingCount
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ i ∈ Finset.range m, ∑ k : Fin K, (if p.route l i ω = some k then 1 else 0)
      ≤ ∑ i ∈ Finset.range m, 1 := by
        apply Finset.sum_le_sum; intro i _
        rcases h : p.route l i ω with _ | k0
        · simp
        · simp
    _ = m := by simp

lemma renewalSum_succ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (r : PositiveIID Ω μ) (m : ℕ) (ω : Ω) :
    renewalSum r (m + 1) ω = renewalSum r m ω + r.beta m ω := by
  simp [renewalSum, Finset.sum_range_succ]

lemma renewalSum_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (r : PositiveIID Ω μ) (ω : Ω) : Monotone (fun m => renewalSum r m ω) := by
  intro a b hab
  simp only [renewalSum]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hab)

lemma exists_gt_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (r : PositiveIID Ω μ) (ω : Ω) (hg : RenewalGood r ω) (hm : 0 < renewalMean r) (t : ℝ≥0) :
    ∃ N, t < renewalSum r N ω := by
  by_contra h
  push Not at h
  have h0 : Tendsto (fun m : ℕ => (renewalSum r m ω : ℝ) / m) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => div_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg _))
      (fun m => div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 (h m)) (Nat.cast_nonneg _))
      (tendsto_const_div_atTop_nhds_zero_nat _)
  have := tendsto_nhds_unique hg h0
  linarith

lemma ext_le_sup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (r : PositiveIID Ω μ) (u t : ℝ≥0) (ω : Ω) :
    ((externalCount r u t ω : ℕ) : ℝ≥0∞) ≤
      ⨆ m : ℕ, ⨆ (_ : renewalSum r m ω ≤ t), ((m + 1 : ℕ) : ℝ≥0∞) := by
  unfold externalCount
  set s : Set ℕ := {n : ℕ | n = 0 ∨ u + renewalSum r (n - 1) ω ≤ t}
  by_cases hb : BddAbove s
  · have hmem : sSup s ∈ s := Nat.sSup_mem ⟨0, Or.inl rfl⟩ hb
    rcases hmem with h0 | h1
    · rw [h0]; simp
    · by_cases he : sSup s = 0
      · rw [he]; simp
      · have hle : renewalSum r (sSup s - 1) ω ≤ t := le_trans (le_add_self) h1
        refine le_iSup₂_of_le (sSup s - 1) hle ?_
        have : sSup s - 1 + 1 = sSup s := Nat.sub_add_cancel (Nat.pos_of_ne_zero he)
        rw [this]
  · rw [Nat.sSup_of_not_bddAbove hb]; simp

lemma ext_spec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (r : PositiveIID Ω μ) (u t : ℝ≥0) (ω : Ω) (hN : ∃ N, t < renewalSum r N ω) :
    (externalCount r u t ω = 0 ∧ t < u) ∨
    (externalCount r u t ω ≠ 0 ∧ u + renewalSum r (externalCount r u t ω - 1) ω ≤ t) := by
  unfold externalCount
  set s : Set ℕ := {n : ℕ | n = 0 ∨ u + renewalSum r (n - 1) ω ≤ t}
  obtain ⟨N, hN⟩ := hN
  have hb : BddAbove s := by
    refine ⟨N, fun n hn => ?_⟩
    rcases hn with h0 | h1
    · omega
    · by_contra hlt
      push Not at hlt
      have : renewalSum r N ω ≤ renewalSum r (n - 1) ω := renewalSum_mono r ω (by omega)
      have : renewalSum r (n - 1) ω ≤ t := le_trans le_add_self h1
      exact absurd hN (not_lt.2 (by order))
  have hmem : sSup s ∈ s := Nat.sSup_mem ⟨0, Or.inl rfl⟩ hb
  by_cases he : sSup s = 0
  · left
    refine ⟨he, ?_⟩
    have h1 : (1 : ℕ) ∉ s := by
      intro h; have := le_csSup hb h; omega
    simp only [s, Set.mem_setOf_eq, one_ne_zero, false_or, Nat.sub_self, not_le] at h1
    simpa [renewalSum] using h1
  · right
    refine ⟨he, ?_⟩
    rcases hmem with h0 | h1
    · exact absurd h0 he
    · exact h1

lemma station_T_le {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω) (ω : Ω) (hω : PrimitiveGood n.primitives ω) (x : S) (t : ℝ≥0) (k : Fin K) :
    (n.path x ω).T t k ≤ t := by
  have hreg := n.regular x ω hω
  have he := n.station_effort x ω hω t (d.station k)
  have hY := (hreg.2.1 t (d.station k)).2
  have hT : (n.path x ω).T t k ≤
      ∑ k' ∈ Finset.univ.filter (fun k' => d.station k' = d.station k), (n.path x ω).T t k' :=
    Finset.single_le_sum (f := fun k' => (n.path x ω).T t k')
      (fun k' _ => (hreg.1 t k').2.2.1) (by simp)
  linarith

end BQ3_PB

open BQ3_PB in
theorem solution {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω) (ω : Ω)
    (hω : PrimitiveGood n.primitives ω) (x : S) (t : ℝ≥0) :
    ((n.zMass (n.process.X x t ω) : ℝ≥0∞) ≤ (n.zMass x : ℝ≥0∞) +
      ∑ k : {k : Fin K // k ∈ d.external},
        ⨆ m : ℕ, ⨆ (_ : renewalSum (n.primitives.xi k) m ω ≤ t), ((m + 1 : ℕ) : ℝ≥0∞)) ∧
    (∀ k : {k : Fin K // k ∈ d.external},
      ((n.states.coordinates (n.process.X x t ω)).1.u k : ℝ≥0∞) ≤
        (((n.states.coordinates x).1.u k - t : ℝ≥0) : ℝ≥0∞) +
        ⨆ m : ℕ, ⨆ (_ : renewalSum (n.primitives.xi k) m ω ≤ t),
          ((n.primitives.xi k).beta m ω : ℝ≥0∞)) ∧
    (∀ k : {k : Fin K // k ∉ d.external},
      (n.states.coordinates (n.process.X x t ω)).1.u k = 0) ∧
    (∀ k : Fin K,
      ((n.states.coordinates (n.process.X x t ω)).1.v k : ℝ≥0∞) ≤
        (if (n.path x ω).D t k = 0 then ((n.states.coordinates x).1.v k : ℝ≥0∞) else 0) +
        ⨆ m : ℕ, ⨆ (_ : renewalSum (n.primitives.gamma k) m ω ≤ t),
          ((n.primitives.gamma k).beta m ω : ℝ≥0∞)) := by
  set st := (n.states.coordinates (n.process.X x t ω)).1 with hst
  set s0 := (n.states.coordinates x).1 with hs0
  have hvalid : ValidState d st := (n.states.coordinates (n.process.X x t ω)).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · 
    have hq : ∀ k, (queueCount st k : ℝ) = queueCount s0 k + (n.arrivals x ω t k : ℝ)
        - (n.departures x ω t k : ℝ) := by
      intro k
      have hc := n.count_identification x ω hω t k
      have hc0 := (n.count_identification x ω hω 0 k).2.2
      have hf := n.flow x ω hω t k
      rw [n.initial x ω hω] at hc0
      rw [← hc.2.2, hf, hc0, hc.1, hc.2.1]
    have hsumR : (∑ k, (queueCount st k : ℝ)) = ∑ k, (queueCount s0 k : ℝ) +
        ∑ k, (n.arrivals x ω t k : ℝ) - ∑ k, (n.departures x ω t k : ℝ) := by
      rw [Finset.sum_congr rfl (fun k _ => hq k), Finset.sum_sub_distrib, Finset.sum_add_distrib]
    set ext : Fin K → ℕ := fun k => if h : k ∈ d.external then
        externalCount (n.primitives.xi ⟨k, h⟩) (s0.u k) t ω else 0 with hext
    have harr : ∑ k, n.arrivals x ω t k ≤ ∑ k, ext k + ∑ l, n.departures x ω t l := by
      have : ∀ k, n.arrivals x ω t k = ext k +
          ∑ l, routingCount n.primitives l k (n.departures x ω t l) ω := fun k =>
        n.routing x ω hω t k
      rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib]
      refine Nat.add_le_add_left ?_ _
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun l _ => routing_sum_le _ l _ ω)
    have harrR : (∑ k, (n.arrivals x ω t k : ℝ)) ≤ ∑ k, (ext k : ℝ) +
        ∑ l, (n.departures x ω t l : ℝ) := by exact_mod_cast harr
    have hN : ∑ k, queueCount st k ≤ ∑ k, queueCount s0 k + ∑ k, ext k := by
      have : (∑ k, (queueCount st k : ℝ)) ≤ ∑ k, (queueCount s0 k : ℝ) + ∑ k, (ext k : ℝ) := by
        linarith
      exact_mod_cast this
    have hlen : st.jobs.length ≤ s0.jobs.length + ∑ k, ext k := by
      rw [length_eq_sum st.jobs, length_eq_sum s0.jobs]
      exact hN
    have hsub : ∑ k, ext k = ∑ k : {k : Fin K // k ∈ d.external},
        externalCount (n.primitives.xi k) (s0.u k) t ω := by
      exact sum_dite_sub d.external (fun k => externalCount (n.primitives.xi k) (s0.u k.1) t ω)
    rw [hsub] at hlen
    unfold HLNetwork.zMass
    rw [← hst, ← hs0]
    simp only [ENNReal.coe_natCast]
    calc ((st.jobs.length : ℕ) : ℝ≥0∞)
        ≤ ((s0.jobs.length + ∑ k : {k : Fin K // k ∈ d.external},
            externalCount (n.primitives.xi k) (s0.u k) t ω : ℕ) : ℝ≥0∞) := by exact_mod_cast hlen
      _ = (s0.jobs.length : ℝ≥0∞) + ∑ k : {k : Fin K // k ∈ d.external},
            ((externalCount (n.primitives.xi k) (s0.u k) t ω : ℕ) : ℝ≥0∞) := by push_cast; rfl
      _ ≤ _ := by gcongr with k; exact ext_le_sup _ _ _ _
  · 
    intro k
    set r := n.primitives.xi k
    have hmean : 0 < renewalMean r := by
      rw [n.primitives.xi_mean k]; exact one_div_pos.2 (d.alpha_pos k.1 k.2)
    have hgood : RenewalGood r ω := hω.1 k
    have hra := n.residual_arrival x ω hω t k
    rw [← hst, ← hs0] at hra
    rcases ext_spec r (s0.u k) t ω (exists_gt_sum r ω hgood hmean t) with ⟨he, hlt⟩ | ⟨he, hle⟩
    · rw [he] at hra
      simp only [renewalSum, Finset.range_zero, Finset.sum_empty, NNReal.coe_zero, add_zero] at hra
      have : st.u k ≤ s0.u k - t := by
        rw [← NNReal.coe_le_coe, NNReal.coe_sub hlt.le, hra]
      calc (st.u k : ℝ≥0∞) ≤ ((s0.u k - t : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast this
        _ ≤ _ := le_self_add
    · set e := externalCount r (s0.u k) t ω
      have hS : renewalSum r e ω = renewalSum r (e - 1) ω + r.beta (e - 1) ω := by
        have : e = (e - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero he)).symm
        conv_lhs => rw [this]
        exact renewalSum_succ r (e - 1) ω
      have hleR : ((s0.u k : ℝ) + renewalSum r (e - 1) ω) ≤ t := by exact_mod_cast hle
      have hb : st.u k ≤ r.beta (e - 1) ω := by
        rw [← NNReal.coe_le_coe, hra, hS, NNReal.coe_add]
        linarith
      have hcond : renewalSum r (e - 1) ω ≤ t := le_trans le_add_self hle
      calc (st.u k : ℝ≥0∞) ≤ (r.beta (e - 1) ω : ℝ≥0∞) := by exact_mod_cast hb
        _ ≤ ⨆ m : ℕ, ⨆ (_ : renewalSum r m ω ≤ t), (r.beta m ω : ℝ≥0∞) :=
          le_iSup₂_of_le (e - 1) hcond le_rfl
        _ ≤ _ := le_add_self
  · intro k
    exact (hvalid.2.1 k).2 k.2
  · 
    intro k
    set r := n.primitives.gamma k
    by_cases hq : queueCount st k = 0
    · rw [((hvalid.2.2.1 k).1 hq).1]; simp
    · have hrs := n.residual_service x ω hω t k
      simp only [← hst, ← hs0, hq, if_false] at hrs
      have hcs := n.cumulative_service x ω hω t k
      rw [← hs0] at hcs
      have hTt := station_T_le n ω hω x t k
      have hT0 : 0 ≤ (n.path x ω).T t k := ((n.regular x ω hω).1 t k).2.2.1
      have hD := (n.count_identification x ω hω t k).2.1
      set D := n.departures x ω t k
      unfold serviceWork at hrs hcs
      by_cases hz : queueCount s0 k = 0
      · simp only [hz, if_true] at hrs hcs
        rw [renewalSum_succ, NNReal.coe_add] at hrs
        have hb : st.v k ≤ r.beta D ω := by
          rw [← NNReal.coe_le_coe, hrs]; linarith
        have hcond : renewalSum r D ω ≤ t := by
          rw [← NNReal.coe_le_coe]; linarith
        calc (st.v k : ℝ≥0∞) ≤ (r.beta D ω : ℝ≥0∞) := by exact_mod_cast hb
          _ ≤ ⨆ m : ℕ, ⨆ (_ : renewalSum r m ω ≤ t), (r.beta m ω : ℝ≥0∞) :=
            le_iSup₂_of_le D hcond le_rfl
          _ ≤ _ := le_add_self
      · simp only [hz, if_false, Nat.add_one_ne_zero, Nat.add_sub_cancel] at hrs hcs
        by_cases hD0 : D = 0
        · simp only [hD0, renewalSum, Finset.range_zero, Finset.sum_empty, add_zero]
            at hrs
          have hb : st.v k ≤ s0.v k := by
            rw [← NNReal.coe_le_coe, hrs]; linarith
          have hDp : (n.path x ω).D t k = 0 := by rw [hD, hD0]; simp
          rw [if_pos hDp]
          calc (st.v k : ℝ≥0∞) ≤ (s0.v k : ℝ≥0∞) := by exact_mod_cast hb
            _ ≤ _ := le_self_add
        · simp only [hD0, if_false] at hcs
          have hS : renewalSum r D ω = renewalSum r (D - 1) ω + r.beta (D - 1) ω := by
            have : D = (D - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hD0)).symm
            conv_lhs => rw [this]
            exact renewalSum_succ r (D - 1) ω
          rw [hS] at hrs
          simp only [NNReal.coe_add] at hrs hcs
          have hb : st.v k ≤ r.beta (D - 1) ω := by
            rw [← NNReal.coe_le_coe, hrs]; linarith
          have hcond : renewalSum r (D - 1) ω ≤ t := by
            rw [← NNReal.coe_le_coe]; linarith [NNReal.coe_nonneg (s0.v k)]
          calc (st.v k : ℝ≥0∞) ≤ (r.beta (D - 1) ω : ℝ≥0∞) := by exact_mod_cast hb
            _ ≤ ⨆ m : ℕ, ⨆ (_ : renewalSum r m ω ≤ t), (r.beta m ω : ℝ≥0∞) :=
              le_iSup₂_of_le (D - 1) hcond le_rfl
            _ ≤ _ := le_add_self
