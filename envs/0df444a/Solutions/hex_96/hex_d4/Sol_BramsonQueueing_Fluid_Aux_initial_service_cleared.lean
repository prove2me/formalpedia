-- Prove2me | solution 1 for BramsonQueueing.Fluid.Aux.initial_service_cleared
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:52:23.983608+00:00
-- url     : https://prove2.me/submissions/d219665b-81fd-4e0d-a13c-da238807f240

import Definitions.hex_c6.hex_55.Def_BramsonQueueing_Fluid_FluidLimits

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open BramsonQueueing.Fluid

namespace BQ3_IDLE

lemma lin_upper (f : ℕ → ℝ) (L : ℝ) (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 L))
    (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, ∀ n : ℕ, f n ≤ (L + δ) * n + C := by
  have hev : ∀ᶠ n : ℕ in atTop, f n / n < L + δ :=
    h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨∑ i ∈ Finset.range (N + 1), (|f i| + |L + δ| * i), fun n => ?_⟩
  by_cases hn : N + 1 ≤ n
  · have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have := hN n (by omega)
    rw [div_lt_iff₀ hpos] at this
    have : 0 ≤ ∑ i ∈ Finset.range (N + 1), (|f i| + |L + δ| * i) :=
      Finset.sum_nonneg (fun i _ => by positivity)
    linarith
  · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
    have h1 := Finset.single_le_sum (f := fun i : ℕ => |f i| + |L + δ| * (i : ℝ))
      (fun i _ => by positivity) hmem
    have h2 : f n ≤ |f n| := le_abs_self _
    have h3 : 0 ≤ (L + δ) * n + |L + δ| * n := by
      rw [← add_mul]; exact mul_nonneg (by linarith [neg_abs_le (L + δ)]) (Nat.cast_nonneg _)
    linarith

lemma lin_lower (f : ℕ → ℝ) (L : ℝ) (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 L))
    (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, ∀ n : ℕ, (L - δ) * n - C ≤ f n := by
  have h' : Tendsto (fun n : ℕ => (-f n) / n) atTop (𝓝 (-L)) := by
    have := h.neg; simpa [neg_div] using this
  obtain ⟨C, hC⟩ := lin_upper (fun n => -f n) (-L) h' δ hδ
  exact ⟨C, fun n => by have := hC n; linarith⟩

lemma uniform_const {ι : Type*} [Fintype ι] (P : ι → ℝ → Prop)
    (mono : ∀ i a b, a ≤ b → P i a → P i b) (h : ∀ i, ∃ C, P i C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, P i C := by
  choose C hC using h
  refine ⟨∑ i, |C i|, Finset.sum_nonneg (fun i _ => abs_nonneg _), fun i => ?_⟩
  refine mono i _ _ ?_ (hC i)
  exact le_trans (le_abs_self _) (Finset.single_le_sum (f := fun i => |C i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i))

variable {K J : ℕ}

lemma pow_nonneg' (d : NetworkData K J) (n : ℕ) (i l : Fin K) :
    0 ≤ (d.routing.transpose ^ n) i l := by
  induction n generalizing i l with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun m _ => mul_nonneg (ih _ _) (by
      simp only [Matrix.transpose_apply]; exact d.routing_nonneg _ _))

lemma Q_nonneg (d : NetworkData K J) (i l : Fin K) : 0 ≤ routingPotential d i l :=
  tsum_nonneg (fun n => pow_nonneg' d n i l)

lemma Q_eq (d : NetworkData K J) (i k : Fin K) :
    routingPotential d i k = (if i = k then 1 else 0) +
      ∑ l, routingPotential d i l * d.routing k l := by
  unfold routingPotential
  rw [(d.routing_open i k).tsum_eq_zero_add, pow_zero, Matrix.one_apply]
  congr 1
  · have : ∀ n : ℕ, (d.routing.transpose ^ (n + 1)) i k =
        ∑ l, (d.routing.transpose ^ n) i l * d.routing k l := by
      intro n; rw [pow_succ, Matrix.mul_apply]; rfl
    simp_rw [this]
    rw [Summable.tsum_finsetSum (fun l _ => (d.routing_open i l).mul_right _)]
    congr 1; funext l
    exact (d.routing_open i l).tsum_mul_right _

noncomputable def gw (d : NetworkData K J) (j : Fin J) (k : Fin K) : ℝ :=
  if d.station k = j then d.meanService k else 0

noncomputable def hw (d : NetworkData K J) (j : Fin J) (k : Fin K) : ℝ :=
  ∑ i, gw d j i * routingPotential d i k

lemma gw_nonneg (d : NetworkData K J) (j : Fin J) (k : Fin K) : 0 ≤ gw d j k := by
  unfold gw; split_ifs; exact (d.meanService_pos k).le; exact le_rfl

lemma hw_nonneg (d : NetworkData K J) (j : Fin J) (k : Fin K) : 0 ≤ hw d j k :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (gw_nonneg d j i) (Q_nonneg d i k))

lemma hw_eq (d : NetworkData K J) (j : Fin J) (k : Fin K) :
    hw d j k = gw d j k + ∑ l, d.routing k l * hw d j l := by
  unfold hw
  simp_rw [Q_eq d _ k, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp [mul_ite]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun i _ => by ring))

lemma hw_alpha (d : NetworkData K J) (j : Fin J) :
    ∑ k, hw d j k * d.alpha k = traffic d j := by
  unfold hw traffic totalArrival gw
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
  · simp

lemma rs_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (r : PositiveIID Ω μ) (ω : Ω) :
    Monotone (fun m => renewalSum r m ω) := by
  intro a b hab; unfold renewalSum
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

lemma sw_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (r : PositiveIID Ω μ)
    (z : ℕ) (v : ℝ≥0) (ω : Ω) : Monotone (fun m => serviceWork r z v m ω) := by
  intro a b hab
  simp only [serviceWork]
  by_cases hz : z = 0
  · simp only [hz, if_true]; exact rs_mono r ω hab
  · simp only [hz, if_false]
    by_cases ha : a = 0
    · simp only [ha, if_true]; exact zero_le
    · have hb : b ≠ 0 := by omega
      simp only [ha, hb, if_false]
      exact add_le_add_right (rs_mono r ω (by omega)) _

lemma sw_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (r : PositiveIID Ω μ)
    (z : ℕ) (v : ℝ≥0) (m : ℕ) (ω : Ω) :
    (serviceWork r z v m ω : ℝ) ≤ v + renewalSum r m ω := by
  have : serviceWork r z v m ω ≤ v + renewalSum r m ω := by
    simp only [serviceWork]
    by_cases hz : z = 0
    · simp only [hz, if_true]; exact le_add_self
    · simp only [hz, if_false]
      by_cases hm : m = 0
      · simp only [hm, if_true]; exact zero_le
      · simp only [hm, if_false]
        exact add_le_add_right (rs_mono r ω (by omega)) _
  exact_mod_cast this

lemma sw_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (r : PositiveIID Ω μ)
    (z : ℕ) (v : ℝ≥0) (m : ℕ) (ω : Ω) :
    (renewalSum r (m - 1) ω : ℝ) ≤ serviceWork r z v m ω := by
  have : renewalSum r (m - 1) ω ≤ serviceWork r z v m ω := by
    simp only [serviceWork]
    by_cases hz : z = 0
    · simp only [hz, if_true]; exact rs_mono r ω (by omega)
    · simp only [hz, if_false]
      by_cases hm : m = 0
      · simp [hm, renewalSum]
      · simp only [hm, if_false]; exact le_add_self
  exact_mod_cast this

variable {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]

section net
variable (n : HLNetwork d S Ω) {ω : Ω} (hω : PrimitiveGood n.primitives ω)
include hω

lemma qc_eq (x : S) (t : ℝ≥0) (k : Fin K) :
    queueCount (n.states.coordinates (n.process.X x t ω)).1 k + n.departures x ω t k =
      queueCount (n.states.coordinates x).1 k + n.arrivals x ω t k := by
  have h1 := n.flow x ω hω t k
  have hc := n.count_identification x ω hω t k
  have hc0 := (n.count_identification x ω hω 0 k).2.2
  rw [n.initial x ω hω] at hc0
  rw [hc.2.2, hc0, hc.1, hc.2.1] at h1
  have : (queueCount (n.states.coordinates (n.process.X x t ω)).1 k : ℝ) +
      n.departures x ω t k = queueCount (n.states.coordinates x).1 k + n.arrivals x ω t k := by
    linarith
  exact_mod_cast this

lemma T_le (x : S) (t : ℝ≥0) (k : Fin K) : (n.path x ω).T t k ≤ t := by
  have h := n.station_effort x ω hω t (d.station k)
  have hreg := n.regular x ω hω
  have hT : ∀ i, 0 ≤ (n.path x ω).T t i := fun i => (hreg.1 t i).2.2.1
  have hY := (hreg.2.1 t (d.station k)).2
  have : (n.path x ω).T t k ≤ ∑ i ∈ Finset.univ.filter (fun i => d.station i = d.station k),
      (n.path x ω).T t i :=
    Finset.single_le_sum (f := fun i => (n.path x ω).T t i) (fun i _ => hT i) (by simp)
  linarith

lemma term_le (x : S) (u : ℝ≥0) (i : Fin K) :
    (n.path x ω).T u i ≤ (serviceWork (n.primitives.gamma i)
      (queueCount (n.states.coordinates x).1 i) ((n.states.coordinates x).1.v i)
      (queueCount (n.states.coordinates x).1 i + n.arrivals x ω u i) ω : ℝ) ∧
    (0 < queueCount (n.states.coordinates (n.process.X x u ω)).1 i →
      (n.path x ω).T u i < (serviceWork (n.primitives.gamma i)
      (queueCount (n.states.coordinates x).1 i) ((n.states.coordinates x).1.v i)
      (queueCount (n.states.coordinates x).1 i + n.arrivals x ω u i) ω : ℝ)) := by
  have hq := qc_eq n hω x u i
  have hr := n.residual_service x ω hω u i
  have hv := ((n.states.coordinates (n.process.X x u ω)).2.2.2.1 i).2.1
  simp only at hr
  by_cases h0 : queueCount (n.states.coordinates (n.process.X x u ω)).1 i = 0
  · rw [if_pos h0] at hr
    have he : n.departures x ω u i =
        queueCount (n.states.coordinates x).1 i + n.arrivals x ω u i := by omega
    rw [hr, he]; exact ⟨le_rfl, fun h => absurd h0 (by omega)⟩
  · rw [if_neg h0] at hr
    have hvpos := hv (Nat.pos_of_ne_zero h0)
    have hmono := sw_mono (n.primitives.gamma i) (queueCount (n.states.coordinates x).1 i)
      ((n.states.coordinates x).1.v i) ω (show n.departures x ω u i + 1 ≤
        queueCount (n.states.coordinates x).1 i + n.arrivals x ω u i by omega)
    have h1 : (serviceWork (n.primitives.gamma i) (queueCount (n.states.coordinates x).1 i)
        ((n.states.coordinates x).1.v i) (n.departures x ω u i + 1) ω : ℝ) ≤
        serviceWork (n.primitives.gamma i) (queueCount (n.states.coordinates x).1 i)
        ((n.states.coordinates x).1.v i)
        (queueCount (n.states.coordinates x).1 i + n.arrivals x ω u i) ω := by
      exact_mod_cast hmono
    have h2 : (0:ℝ) < (n.states.coordinates (n.process.X x u ω)).1.v i := by
      exact_mod_cast hvpos
    exact ⟨by linarith, fun _ => by linarith⟩

lemma busy (x : S) (t : ℝ≥0) (k : Fin K) (hz : 0 < queueCount (n.states.coordinates x).1 k)
    (hD : n.departures x ω t k = 0) :
    (t : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i => d.station i = d.station k),
      (serviceWork (n.primitives.gamma i)
      (queueCount (n.states.coordinates x).1 i) ((n.states.coordinates x).1.v i)
      (queueCount (n.states.coordinates x).1 i + n.arrivals x ω t i) ω : ℝ) := by
  set j := d.station k
  have hreg := n.regular x ω hω
  have hY0 : (n.path x ω).Y 0 j = 0 := by
    rw [(n.cumulative_zero x ω hω).2.2.2]; rfl
  have hY : (n.path x ω).Y t j = 0 := by
    by_contra hne
    have hpos : (n.path x ω).Y 0 j < (n.path x ω).Y t j := by
      rw [hY0]; exact lt_of_le_of_ne (hreg.2.1 t j).2 (Ne.symm hne)
    obtain ⟨u, hu, hW⟩ := n.nonidling x ω hω j 0 t zero_le hpos
    rw [n.workload x ω hω u j] at hW

    have hDu : n.departures x ω u k = 0 := by
      have hm := (hreg.2.2.1 k).2.1 hu.2
      have e1 := (n.count_identification x ω hω u k).2.1
      have e2 := (n.count_identification x ω hω t k).2.1
      simp only at hm
      rw [e1, e2, hD] at hm
      have : (n.departures x ω u k : ℝ) ≤ 0 := by exact_mod_cast hm
      exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le _)
    have hq := qc_eq n hω x u k
    have hne' : 0 < queueCount (n.states.coordinates (n.process.X x u ω)).1 k := by omega
    have hstrict := (term_le n hω x u k).2 hne'
    have hsum : ∑ i ∈ Finset.univ.filter (fun i => d.station i = j), (n.path x ω).T u i <
        ∑ i ∈ Finset.univ.filter (fun i => d.station i = j),
        (serviceWork (n.primitives.gamma i)
        (queueCount (n.states.coordinates x).1 i) ((n.states.coordinates x).1.v i)
        (queueCount (n.states.coordinates x).1 i + n.arrivals x ω u i) ω : ℝ) :=
      Finset.sum_lt_sum (fun i _ => (term_le n hω x u i).1) ⟨k, by simp [j], hstrict⟩
    linarith
  have h1 := n.station_effort x ω hω t j
  have h2 := n.workload x ω hω t j
  have h3 := (hreg.2.1 t j).1
  rw [hY] at h1
  linarith

end net

lemma key_alg (d : NetworkData K J) (j : Fin J) (z ext Nn dep : Fin K → ℝ)
    (rc : Fin K → Fin K → ℝ) (δ C0 : ℝ)
    (hN : ∀ i, Nn i = z i + ext i + ∑ k, rc k i)
    (hrc : ∀ k i, rc k i ≤ (d.routing k i + δ) * dep k + C0)
    (hdep : ∀ i, dep i ≤ Nn i) :
    ∑ i, gw d j i * Nn i ≤ ∑ i, hw d j i * z i + ∑ i, hw d j i * ext i +
      δ * (∑ i, hw d j i) * ∑ k, dep k + K * (∑ i, hw d j i) * C0 := by
  set Ph : Fin K → ℝ := fun i => ∑ l, d.routing i l * hw d j l with hPh
  have hPh0 : ∀ i, 0 ≤ Ph i := fun i => Finset.sum_nonneg (fun l _ =>
    mul_nonneg (d.routing_nonneg _ _) (hw_nonneg d j l))
  have hg : ∀ i, gw d j i = hw d j i - Ph i := by intro i; have := hw_eq d j i; simp only [hPh]; linarith
  have e1 : ∑ i, gw d j i * Nn i = ∑ i, hw d j i * Nn i - ∑ i, Ph i * Nn i := by
    simp_rw [hg, sub_mul, Finset.sum_sub_distrib]
  have e2 : ∑ i, hw d j i * Nn i = ∑ i, hw d j i * z i + ∑ i, hw d j i * ext i +
      ∑ i, hw d j i * ∑ k, rc k i := by
    simp_rw [hN, mul_add, Finset.sum_add_distrib]
  have e3 : ∑ i, hw d j i * ∑ k, rc k i ≤
      ∑ i, hw d j i * ∑ k, ((d.routing k i + δ) * dep k + C0) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun k _ => hrc k i)) (hw_nonneg d j i))
  have e4 : ∀ i, hw d j i * ∑ k, ((d.routing k i + δ) * dep k + C0) =
      ∑ k, (d.routing k i * hw d j i) * dep k + δ * hw d j i * ∑ k, dep k +
        K * hw d j i * C0 := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [show (K : ℝ) * hw d j i * C0 = ∑ _k : Fin K, hw d j i * C0 by simp; ring]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have e5 : ∑ i, ∑ k, (d.routing k i * hw d j i) * dep k = ∑ k, Ph k * dep k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [hPh, Finset.sum_mul]
  have e6 : ∑ k, Ph k * dep k ≤ ∑ i, Ph i * Nn i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hdep i) (hPh0 i))
  have e7 : ∑ i, hw d j i * ∑ k, ((d.routing k i + δ) * dep k + C0) =
      ∑ k, Ph k * dep k + δ * (∑ i, hw d j i) * ∑ k, dep k + K * (∑ i, hw d j i) * C0 := by
    simp_rw [e4, Finset.sum_add_distrib, e5]
    have a1 : ∑ x, δ * hw d j x * ∑ k, dep k = δ * (∑ i, hw d j i) * ∑ k, dep k := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have a2 : ∑ x, (K : ℝ) * hw d j x * C0 = K * (∑ i, hw d j i) * C0 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [a1, a2]
  linarith

lemma ext_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (r : PositiveIID Ω μ) (ω : Ω)
    (a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ)
    (hg : Tendsto (fun m : ℕ => (renewalSum r m ω : ℝ) / m) atTop (𝓝 (1 / a))) :
    ∃ C : ℝ, ∀ u t : ℝ≥0, (externalCount r u t ω : ℝ) ≤ (a + δ) * t + C := by
  have hlt : 1/(a+δ) < 1/a := one_div_lt_one_div_of_lt ha (by linarith)
  obtain ⟨C, hC⟩ := lin_lower _ _ hg (1/a - 1/(a+δ)) (by linarith)
  have h1 : 1/a - (1/a - 1/(a+δ)) = 1/(a+δ) := by ring
  set C' := max C 0 with hC'def
  have hC' : C ≤ C' := le_max_left _ _
  have hC'0 : 0 ≤ C' := le_max_right _ _
  refine ⟨1 + (a+δ) * C', fun u t => ?_⟩
  have hapos : 0 < a + δ := by linarith
  have hB : ∀ m ∈ {m : ℕ | m = 0 ∨ u + renewalSum r (m - 1) ω ≤ t},
      (m : ℝ) ≤ 1 + (a+δ) * (t + C') := by
    intro m hm
    have hnn : 0 ≤ (a+δ) * ((t:ℝ) + C') := mul_nonneg hapos.le (add_nonneg (NNReal.coe_nonneg t) hC'0)
    rcases hm with hm | hm
    · subst hm; simp only [Nat.cast_zero]; linarith
    · have hS : (renewalSum r (m-1) ω : ℝ) ≤ t := by
        have : renewalSum r (m-1) ω ≤ t := le_trans le_add_self hm
        exact_mod_cast this
      have h2 := hC (m-1); rw [h1] at h2
      have h3 : 1/(a+δ) * ((m-1 : ℕ) : ℝ) ≤ t + C' := by linarith
      have hm1 : ((m - 1 : ℕ) : ℝ) ≤ (a+δ) * (t + C') := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hapos] at h3
        linarith
      have : (m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) + 1 := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp
        · rw [Nat.cast_sub h]; simp
      linarith
  have hle : externalCount r u t ω ≤ ⌊1 + (a+δ)*((t:ℝ) + C')⌋₊ := by
    unfold externalCount
    exact csSup_le ⟨0, Or.inl rfl⟩ (fun m hm => Nat.le_floor (hB m hm))
  have hnn : 0 ≤ 1 + (a+δ) * ((t:ℝ) + C') := by
    have := mul_nonneg hapos.le (add_nonneg (NNReal.coe_nonneg t) hC'0); linarith
  have : (externalCount r u t ω : ℝ) ≤ 1 + (a+δ)*((t:ℝ)+C') :=
    le_trans (by exact_mod_cast hle) (Nat.floor_le hnn)
  have e : (a+δ)*((t:ℝ)+C') = (a+δ)*t + (a+δ)*C' := by ring
  linarith

noncomputable def extc (n : HLNetwork d S Ω) (ω : Ω) (x : S) (t : ℝ≥0) (i : Fin K) : ℕ :=
  if h : i ∈ d.external then
    externalCount (n.primitives.xi ⟨i, h⟩) ((n.states.coordinates x).1.u i) t ω else 0

section net2
variable (n : HLNetwork d S Ω) {ω : Ω} (hω : PrimitiveGood n.primitives ω)
include hω

lemma consts (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ i m, (renewalSum (n.primitives.gamma i) m ω : ℝ) ≤ (d.meanService i + δ) * m + C) ∧
    (∀ i m, d.meanService i / 2 * m - C ≤ (renewalSum (n.primitives.gamma i) m ω : ℝ)) ∧
    (∀ k l m, (routingCount n.primitives k l m ω : ℝ) ≤ (d.routing k l + δ) * m + C) ∧
    (∀ i x t, (extc n ω x t i : ℝ) ≤ (d.alpha i + δ) * t + C) := by
  have hg : ∀ i, Tendsto (fun m : ℕ => (renewalSum (n.primitives.gamma i) m ω : ℝ) / m) atTop
      (𝓝 (d.meanService i)) := by
    intro i; have := hω.2.1 i; unfold RenewalGood at this
    rwa [n.primitives.gamma_mean i] at this
  obtain ⟨C1, hC1, h1⟩ := uniform_const
    (fun i C => ∀ m, (renewalSum (n.primitives.gamma i) m ω : ℝ) ≤ (d.meanService i + δ) * m + C)
    (fun i a b hab h m => le_trans (h m) (by linarith))
    (fun i => lin_upper _ _ (hg i) δ hδ)
  obtain ⟨C2, hC2, h2⟩ := uniform_const
    (fun i C => ∀ m, d.meanService i / 2 * m - C ≤ (renewalSum (n.primitives.gamma i) m ω : ℝ))
    (fun i a b hab h m => le_trans (by linarith) (h m))
    (fun i => by
      obtain ⟨C, hC⟩ := lin_lower _ _ (hg i) (d.meanService i / 2)
        (by have := d.meanService_pos i; linarith)
      exact ⟨C, fun m => by have := hC m; linarith⟩)
  obtain ⟨C3, hC3, h3⟩ := uniform_const
    (fun (p : Fin K × Fin K) C => ∀ m, (routingCount n.primitives p.1 p.2 m ω : ℝ) ≤
      (d.routing p.1 p.2 + δ) * m + C)
    (fun i a b hab h m => le_trans (h m) (by linarith))
    (fun p => lin_upper _ _ (hω.2.2 p.1 p.2) δ hδ)
  obtain ⟨C4, hC4, h4⟩ := uniform_const
    (fun i C => ∀ x t, (extc n ω x t i : ℝ) ≤ (d.alpha i + δ) * t + C)
    (fun i a b hab h x t => le_trans (h x t) (by linarith))
    (fun i => by
      by_cases hi : i ∈ d.external
      · have ha := d.alpha_pos i hi
        have hgx := hω.1 ⟨i, hi⟩
        unfold RenewalGood at hgx
        rw [n.primitives.xi_mean ⟨i, hi⟩] at hgx
        obtain ⟨C, hC⟩ := ext_one _ ω _ δ ha hδ hgx
        refine ⟨C, fun x t => ?_⟩
        unfold extc; rw [dif_pos hi]; exact hC _ _
      · refine ⟨0, fun x t => ?_⟩
        unfold extc; rw [dif_neg hi, d.alpha_zero i hi]
        simp only [Nat.cast_zero, zero_add, add_zero]
        exact mul_nonneg hδ.le (NNReal.coe_nonneg t))
  refine ⟨C1 + C2 + C3 + C4, by positivity, fun i m => ?_, fun i m => ?_, fun k l m => ?_,
    fun i x t => ?_⟩
  · have := h1 i m; linarith
  · have := h2 i m; linarith
  · have := h3 (k, l) m; linarith
  · have := h4 i x t; linarith

end net2

lemma len_sum (l : List (Fin K × ℝ≥0)) :
    ∑ k, (l.filter (fun a => a.1 = k)).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have : ∀ k, ((a :: l).filter (fun a => a.1 = k)).length =
        (l.filter (fun a => a.1 = k)).length + if a.1 = k then 1 else 0 := by
      intro k; by_cases h : a.1 = k <;> simp [h]
    rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib, ih,
      Finset.sum_ite_eq]
    simp

lemma z_le_size {d : NetworkData K J} (n : HLNetwork d S Ω) (x : S) :
    ∑ k, (queueCount (n.states.coordinates x).1 k : ℝ) ≤ n.size x := by
  have h1 : ∑ k, queueCount (n.states.coordinates x).1 k =
      (n.states.coordinates x).1.jobs.length := len_sum _
  have h2 : ((n.states.coordinates x).1.jobs.length : ℝ≥0) ≤ n.size x := by
    unfold HLNetwork.size stateSize
    rw [add_assoc]; exact le_self_add
  have h3 : ((n.states.coordinates x).1.jobs.length : ℝ) ≤ n.size x := by exact_mod_cast h2
  rw [← h1] at h3; push_cast at h3; exact h3

lemma v_le_size {d : NetworkData K J} (n : HLNetwork d S Ω) (x : S) :
    ∑ k, ((n.states.coordinates x).1.v k : ℝ) ≤ n.size x := by
  have h2 : ∑ k, (n.states.coordinates x).1.v k ≤ n.size x := by
    unfold HLNetwork.size stateSize; exact le_add_self
  exact_mod_cast h2

noncomputable def Hs (d : NetworkData K J) (j : Fin J) : ℝ := ∑ k, hw d j k
noncomputable def MD (d : NetworkData K J) : ℝ := ∑ l, 2 / d.meanService l
noncomputable def Lc (d : NetworkData K J) (j : Fin J) : ℝ :=
  Hs d j + Hs d j * MD d + ∑ i, (d.alpha i + 1) + K * MD d

lemma Hs_nonneg (d : NetworkData K J) (j : Fin J) : 0 ≤ Hs d j :=
  Finset.sum_nonneg (fun k _ => hw_nonneg d j k)

lemma MD_nonneg (d : NetworkData K J) : 0 ≤ MD d :=
  Finset.sum_nonneg (fun l _ => div_nonneg (by norm_num) (d.meanService_pos l).le)

section net3
variable (n : HLNetwork d S Ω) {ω : Ω} (hω : PrimitiveGood n.primitives ω)
include hω

lemma upper (j : Fin J) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ C : ℝ, ∀ x (t : ℝ≥0),
    ∑ i ∈ Finset.univ.filter (fun i => d.station i = j),
      (serviceWork (n.primitives.gamma i)
      (queueCount (n.states.coordinates x).1 i) ((n.states.coordinates x).1.v i)
      (queueCount (n.states.coordinates x).1 i + n.arrivals x ω t i) ω : ℝ) ≤
    (traffic d j + δ * Lc d j) * t + (2 + Hs d j) * n.size x + C := by
  obtain ⟨C0, hC0, hSup, hSlo, hRt, hE⟩ := consts n hω δ hδ
  set CD : ℝ := K + MD d * C0 with hCD
  have hCD0 : 0 ≤ CD := by have := MD_nonneg d; positivity
  have hHs := Hs_nonneg d j
  refine ⟨(Hs d j + K * Hs d j + 2 * K) * C0 + (Hs d j + K) * CD, fun x t => ?_⟩
  set z : Fin K → ℝ := fun i => (queueCount (n.states.coordinates x).1 i : ℝ) with hz
  set v : Fin K → ℝ := fun i => ((n.states.coordinates x).1.v i : ℝ) with hv
  set ar : Fin K → ℝ := fun i => (n.arrivals x ω t i : ℝ) with har
  set dp : Fin K → ℝ := fun i => (n.departures x ω t i : ℝ) with hdp
  set e : Fin K → ℝ := fun i => (extc n ω x t i : ℝ) with he
  set Nn : Fin K → ℝ := fun i => z i + ar i with hNn
  set rcr : Fin K → Fin K → ℝ := fun k i =>
    (routingCount n.primitives k i (n.departures x ω t k) ω : ℝ) with hrcr
  have hN : ∀ i, Nn i = z i + e i + ∑ k, rcr k i := by
    intro i
    have := n.routing x ω hω t i
    simp only [hNn, hz, har, he, hrcr, extc]
    rw [this]; push_cast; ring
  have hrc : ∀ k i, rcr k i ≤ (d.routing k i + δ) * dp k + C0 := fun k i => hRt k i _
  have hrc_le : ∀ k i, rcr k i ≤ dp k := by
    intro k i
    simp only [hrcr, hdp]
    have : routingCount n.primitives k i (n.departures x ω t k) ω ≤ n.departures x ω t k := by
      unfold routingCount
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    exact_mod_cast this
  have hdep : ∀ i, dp i ≤ Nn i := by
    intro i
    have := qc_eq n hω x t i
    simp only [hdp, hNn, hz, har]
    have h' : n.departures x ω t i ≤ queueCount (n.states.coordinates x).1 i +
      n.arrivals x ω t i := by omega
    exact_mod_cast h'
  have hdpb : ∀ l, dp l ≤ 1 + 2 / d.meanService l * (t + C0) := by
    intro l
    have hm := d.meanService_pos l
    have h1 := sw_ge (n.primitives.gamma l) (queueCount (n.states.coordinates x).1 l)
      ((n.states.coordinates x).1.v l) (n.departures x ω t l) ω
    have h2 := n.cumulative_service x ω hω t l
    have h3 := T_le n hω x t l
    have h4 := hSlo l (n.departures x ω t l - 1)
    have h5 : d.meanService l / 2 * ((n.departures x ω t l - 1 : ℕ) : ℝ) ≤ t + C0 := by
      linarith
    have h6 : ((n.departures x ω t l - 1 : ℕ) : ℝ) ≤ 2 / d.meanService l * (t + C0) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]; linarith
    have h7 : (n.departures x ω t l : ℝ) ≤ ((n.departures x ω t l - 1 : ℕ) : ℝ) + 1 := by
      rcases Nat.eq_zero_or_pos (n.departures x ω t l) with h | h
      · rw [h]; simp
      · rw [Nat.cast_sub h]; simp
    simp only [hdp]; linarith
  have hSd : ∑ k, dp k ≤ MD d * t + CD := by
    have := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hdpb l)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    simp only [hCD, MD]; linarith
  have hSn : ∑ i, Nn i ≤ ∑ i, z i + ∑ i, e i + K * ∑ k, dp k := by
    have : ∀ i, Nn i ≤ z i + e i + ∑ k, dp k := by
      intro i; rw [hN i]
      have := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hrc_le k i); linarith
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => this i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith
  have hSe : ∑ i, hw d j i * e i ≤ traffic d j * t + δ * Hs d j * t + Hs d j * C0 := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hE i x t) (hw_nonneg d j i))
    have e1 : ∑ i, hw d j i * ((d.alpha i + δ) * t + C0) =
        (∑ i, hw d j i * d.alpha i) * t + δ * Hs d j * t + Hs d j * C0 := by
      simp only [Hs, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e1, hw_alpha] at h; simpa [he] using h
  have hSe2 : ∑ i, e i ≤ (∑ i, (d.alpha i + 1)) * t + K * C0 := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hE i x t)
    have h' : ∑ i, ((d.alpha i + δ) * (t:ℝ) + C0) ≤ ∑ i, ((d.alpha i + 1) * t + C0) :=
      Finset.sum_le_sum (fun i _ => by nlinarith [NNReal.coe_nonneg t])
    have e2 : ∑ i, ((d.alpha i + 1) * (t:ℝ) + C0) = (∑ i, (d.alpha i + 1)) * t + K * C0 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]; simp
    simp only [he]; linarith
  have hzs : ∑ i, z i ≤ n.size x := z_le_size n x
  have hvs : ∑ i, v i ≤ n.size x := v_le_size n x
  have hz0 : ∀ i, 0 ≤ z i := fun i => Nat.cast_nonneg _
  have hhz : ∑ i, hw d j i * z i ≤ Hs d j * ∑ i, z i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun k => hw d j k) (fun k _ => hw_nonneg d j k)
        (Finset.mem_univ i)) (hz0 i))
  have key := key_alg d j z e Nn dp rcr δ C0 hN hrc hdep
  rw [show ∑ i, hw d j i = Hs d j from rfl] at key

  have hL : ∑ i ∈ Finset.univ.filter (fun i => d.station i = j),
      (serviceWork (n.primitives.gamma i)
      (queueCount (n.states.coordinates x).1 i) ((n.states.coordinates x).1.v i)
      (queueCount (n.states.coordinates x).1 i + n.arrivals x ω t i) ω : ℝ) ≤
      ∑ i, (v i + gw d j i * Nn i + δ * Nn i + C0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hN0 : 0 ≤ Nn i := by simp only [hNn, hz, har]; positivity
    have hv0 : 0 ≤ v i := NNReal.coe_nonneg _
    split_ifs with hi
    · have h1 := sw_le (n.primitives.gamma i) (queueCount (n.states.coordinates x).1 i)
        ((n.states.coordinates x).1.v i)
        (queueCount (n.states.coordinates x).1 i + n.arrivals x ω t i) ω
      have h2 := hSup i (queueCount (n.states.coordinates x).1 i + n.arrivals x ω t i)
      have hg : gw d j i = d.meanService i := by simp [gw, hi]
      rw [hg]
      have : ((queueCount (n.states.coordinates x).1 i + n.arrivals x ω t i : ℕ) : ℝ) = Nn i := by
        simp only [hNn, hz, har]; push_cast; ring
      rw [this] at h2
      simp only [hv]; nlinarith
    · have := gw_nonneg d j i
      nlinarith
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hL

  have p1 : δ * Hs d j * ∑ k, dp k ≤ δ * Hs d j * (MD d * t + CD) :=
    mul_le_mul_of_nonneg_left hSd (by positivity)
  have p2 : δ * Hs d j * CD ≤ Hs d j * CD := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ1 hHs) hCD0; linarith
  have hNn0 : 0 ≤ ∑ i, Nn i := Finset.sum_nonneg (fun i _ => by
    simp only [hNn, hz, har]; positivity)
  have p3 : δ * ∑ i, Nn i ≤ δ * (n.size x + ((∑ i, (d.alpha i + 1)) * t + K * C0) +
      K * (MD d * t + CD)) := by
    apply mul_le_mul_of_nonneg_left _ hδ.le
    have : (K : ℝ) * ∑ k, dp k ≤ K * (MD d * t + CD) :=
      mul_le_mul_of_nonneg_left hSd (Nat.cast_nonneg _)
    linarith
  have hs0 : 0 ≤ (n.size x : ℝ) := NNReal.coe_nonneg _
  have p4 : δ * n.size x ≤ n.size x := mul_le_of_le_one_left hs0 hδ1
  have p5 : δ * (K * C0) ≤ K * C0 := mul_le_of_le_one_left (by positivity) hδ1
  have p6 : δ * (K * CD) ≤ K * CD := mul_le_of_le_one_left (by positivity) hδ1
  have eL : δ * Lc d j * t = δ * Hs d j * t + δ * Hs d j * MD d * t +
      δ * (∑ i, (d.alpha i + 1)) * t + δ * K * MD d * t := by
    unfold Lc; ring
  have hSz' : Hs d j * ∑ i, z i ≤ Hs d j * n.size x := mul_le_mul_of_nonneg_left hzs hHs
  linarith

end net3

lemma Lc_nonneg (d : NetworkData K J) (j : Fin J) : 0 ≤ Lc d j := by
  unfold Lc
  have h1 := Hs_nonneg d j; have h2 := MD_nonneg d
  have h3 : 0 ≤ ∑ i, (d.alpha i + 1) := Finset.sum_nonneg (fun i _ => by
    have : 0 ≤ d.alpha i := by
      by_cases hi : i ∈ d.external
      · exact (d.alpha_pos i hi).le
      · rw [d.alpha_zero i hi]
    linarith)
  positivity

end BQ3_IDLE

open BQ3_IDLE in
theorem solution {K J : ℕ} {d : NetworkData K J} {S Ω : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace Ω]
    (n : HLNetwork d S Ω)
    (hsub : Subcritical d) :
    ∃ c₁ : ℝ≥0, 1 ≤ c₁ ∧ ∀ ω, PrimitiveGood n.primitives ω → ∃ R₀ : ℝ≥0, ∀ R ≥ R₀, ∀ x,
      n.size x ≤ R → ∀ k, 0 < queueCount (n.states.coordinates x).1 k →
        (1 : ℝ) ≤ (n.path x ω).D (c₁ * R) k := by
  set δf : Fin J → ℝ := fun j => min 1 ((1 - traffic d j) / (2 * (Lc d j + 1))) with hδf
  have hρ : ∀ j, 0 < 1 - traffic d j := fun j => by have := hsub j; linarith
  have hδpos : ∀ j, 0 < δf j := fun j => lt_min one_pos (div_pos (hρ j)
    (by have := Lc_nonneg d j; positivity))
  have hδ1 : ∀ j, δf j ≤ 1 := fun j => min_le_left _ _
  have hδL : ∀ j, δf j * Lc d j ≤ (1 - traffic d j) / 2 := by
    intro j
    have hL := Lc_nonneg d j
    have h1 : δf j ≤ (1 - traffic d j) / (2 * (Lc d j + 1)) := min_le_right _ _
    have h2 : δf j * Lc d j ≤ (1 - traffic d j) / (2 * (Lc d j + 1)) * (Lc d j + 1) := by
      have := mul_le_mul_of_nonneg_right h1 hL
      have h3 : 0 ≤ (1 - traffic d j) / (2 * (Lc d j + 1)) := by
        have := hρ j; positivity
      nlinarith
    have h4 : (1 - traffic d j) / (2 * (Lc d j + 1)) * (Lc d j + 1) = (1 - traffic d j) / 2 := by
      field_simp
    linarith
  set cj : Fin J → ℝ := fun j => 2 * (3 + Hs d j) / (1 - traffic d j) with hcj
  have hcj0 : ∀ j, 0 ≤ cj j := fun j => by
    have := Hs_nonneg d j; have := hρ j; simp only [hcj]; positivity
  have hcjeq : ∀ j, (1 - traffic d j) / 2 * cj j = 3 + Hs d j := by
    intro j; have := hρ j; simp only [hcj]; field_simp
  have hcsum0 : 0 ≤ ∑ j, cj j := Finset.sum_nonneg (fun j _ => hcj0 j)
  refine ⟨Real.toNNReal (1 + ∑ j, cj j), ?_, fun ω hω => ?_⟩
  · rw [← Real.toNNReal_one]; exact Real.toNNReal_le_toNNReal (by linarith)
  have hup := fun j => upper n hω j (δf j) (hδpos j) (hδ1 j)
  choose C hC using hup
  refine ⟨Real.toNNReal (∑ j, |C j| + 1), fun R hR x hx k hk => ?_⟩
  by_contra hcon
  push Not at hcon
  set c₁ := Real.toNNReal (1 + ∑ j, cj j) with hc₁
  set t : ℝ≥0 := c₁ * R with ht
  have hD : n.departures x ω t k = 0 := by
    have e := (n.count_identification x ω hω t k).2.1
    rw [e] at hcon
    have : n.departures x ω t k < 1 := by exact_mod_cast hcon
    omega
  have hb := busy n hω x t k hk hD
  set j := d.station k
  have hu := hC j x t
  have hRr : (∑ j, |C j| + 1) ≤ (R : ℝ) := by
    have := (Real.toNNReal_le_iff_le_coe).1 hR; exact this
  have hCj : C j ≤ ∑ j, |C j| := le_trans (le_abs_self _)
    (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j))
  have hR0 : (0 : ℝ) ≤ R := NNReal.coe_nonneg R
  have htR : (t : ℝ) = (1 + ∑ j, cj j) * R := by
    simp only [ht, hc₁, NNReal.coe_mul, Real.coe_toNNReal _ (by linarith : (0:ℝ) ≤ 1 + ∑ j, cj j)]
  have hcjle : cj j ≤ 1 + ∑ j, cj j := by
    have := Finset.single_le_sum (f := cj) (fun j _ => hcj0 j) (Finset.mem_univ j); linarith
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
  have h1 : δf j * Lc d j * t ≤ (1 - traffic d j) / 2 * t := mul_le_mul_of_nonneg_right (hδL j) ht0
  have h2 : (1 - traffic d j) / 2 * (cj j * R) ≤ (1 - traffic d j) / 2 * t := by
    apply mul_le_mul_of_nonneg_left _ (by have := hρ j; positivity)
    rw [htR]; exact mul_le_mul_of_nonneg_right hcjle hR0
  have h3 : (1 - traffic d j) / 2 * (cj j * R) = (3 + Hs d j) * R := by
    rw [← mul_assoc, hcjeq]
  have hxs : (n.size x : ℝ) ≤ R := by exact_mod_cast hx
  have h4 : (2 + Hs d j) * (n.size x : ℝ) ≤ (2 + Hs d j) * R :=
    mul_le_mul_of_nonneg_left hxs (by have := Hs_nonneg d j; positivity)
  have h5 : (traffic d j + δf j * Lc d j) * t = traffic d j * t + δf j * Lc d j * t := by ring
  nlinarith
