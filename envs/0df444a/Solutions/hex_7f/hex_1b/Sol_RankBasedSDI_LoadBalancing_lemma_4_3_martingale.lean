-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.lemma_4_3_martingale
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:13:00.950787+00:00
-- url     : https://prove2.me/submissions/35423f5e-2be9-41d5-b366-0e6405c0e59b

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
import Theorems.hex_25.hex_17.Thm_RankBasedSDI_LoadBalancing_lemma_4_3_compensator
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_l43m
open RankBasedSDI.LoadBalancing
theorem cadlag_measurable_max (f : ℝ → ℝ) (hf : IsCadlag f) :
    Measurable (fun s => f (max s 0)) := by
  set g : ℕ → ℝ → ℝ := fun n s => ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) with hg
  have hgm : ∀ n, Measurable (fun s => f (g n s)) := by
    intro n
    have : (fun s => f (g n s)) =
        (fun k : ℕ => f (((k : ℝ) + 1) / ((n : ℝ) + 1))) ∘ (fun s : ℝ => ⌊((n : ℝ) + 1) * s⌋₊) :=
      rfl
    rw [this]
    exact measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))
  refine measurable_of_tendsto_metrizable hgm ?_
  rw [tendsto_pi_nhds]
  intro s
  have hc := hf.1 (max s 0) (le_max_right _ _)
  refine hc.tendsto.comp ?_
  have hlow : ∀ n : ℕ, max s 0 < g n s := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [hg]
    rw [lt_div_iff₀ hn]
    rcases le_total 0 s with hs | hs
    · rw [max_eq_left hs]
      have := Nat.lt_floor_add_one (((n : ℝ) + 1) * s)
      linarith
    · rw [max_eq_right hs]
      have : (0 : ℝ) ≤ (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) := Nat.cast_nonneg _
      linarith
  have hup : ∀ n : ℕ, g n s ≤ max s 0 + 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    show ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) ≤ max s 0 + 1 / ((n : ℝ) + 1)
    rw [div_le_iff₀ hn]
    have key : (max s 0 + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * max s 0 + 1 := by
      field_simp
    rw [key]
    have : (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) ≤ ((n : ℝ) + 1) * max s 0 := by
      rcases le_total 0 s with hs | hs
      · rw [max_eq_left hs]; exact Nat.floor_le (by positivity)
      · rw [max_eq_right hs, Nat.floor_eq_zero.2 (by nlinarith)]; simp
    linarith
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Filter.Eventually.of_forall fun n => (hlow n).le⟩
  have h2 : Tendsto (fun n : ℕ => max s 0 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (max s 0)) := by
    have := (tendsto_const_nhds (x := max s 0)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => (hlow n).le) hup

theorem meas_rankCount {N : ℕ} (i : Fin N) :
    Measurable (fun x : Fin N → ℝ => rankCount x i) := by
  classical
  unfold rankCount
  simp only [Finset.card_filter]
  refine (Finset.measurable_sum _ fun j _ => ?_).add (Finset.measurable_sum _ fun j _ => ?_)
  · exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const
  · refine Measurable.ite ?_ measurable_const measurable_const
    by_cases hji : j ≤ i
    · simp only [hji, true_and]
      exact measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)
    · simp only [hji, false_and, Set.setOf_false, MeasurableSet.empty]

theorem meas_rank {N : ℕ} (i : Fin N) : Measurable (fun x : Fin N → ℝ => rank x i) := by
  refine measurable_to_countable' fun k => ?_
  have : (fun x : Fin N → ℝ => rank x i) ⁻¹' {k} =
      (fun x : Fin N → ℝ => rankCount x i - 1) ⁻¹' {k.val} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff]
    rfl
  rw [this]
  exact ((meas_rankCount i).sub_const 1) (measurableSet_singleton _)

theorem p_le_one {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (r : Fin N) : S.p r ≤ 1 := by
  rw [← S.p_sum]
  exact Finset.single_le_sum (f := S.p) (fun j _ => S.p_nonneg j) (Finset.mem_univ r)

variable {N : ℕ}
/-! ### Interval integrability of the rank-based integrand -/

theorem pint {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) (ω : Ω)
    (i : Fin N) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x => S.p (rank (fun j => S.X n j ω x) i)) volume a b := by
  set q : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω x) i) with hq
  set q' : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω (max x 0)) i) with hq'
  have hq'm : Measurable q' := by
    have h1 : Measurable (fun x : ℝ => fun j => S.X n j ω (max x 0)) :=
      measurable_pi_lambda _ fun j => cadlag_measurable_max _ (S.X_cadlag n j ω)
    exact (measurable_of_countable S.p).comp ((meas_rank i).comp h1)
  have hsub : Set.uIcc a b ⊆ Set.Ici 0 := fun x hx =>
    Set.mem_Ici.2 (le_trans (le_min ha hb) hx.1)
  have h1 : IntegrableOn q' (Set.uIcc a b) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne
      hq'm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (S.p_nonneg _)]
    exact p_le_one S _
  have h2 : IntegrableOn q (Set.uIcc a b) := by
    refine h1.congr_fun (fun x hx => ?_) measurableSet_uIcc
    simp only [hq, hq', max_eq_left (Set.mem_Ici.1 (hsub hx))]
  exact h2.intervalIntegrable

theorem pois_shift1 (r : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 1} = (r : ℝ) * (poissonMeasure r).real {n} := by
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp

theorem pois_shift2 (r : ℝ≥0) (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 2} =
    (r : ℝ) ^ 2 * (poissonMeasure r).real {n} := by
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h3 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem pois_one (r : ℝ≥0) : HasSum (fun n ↦ (poissonMeasure r).real {n}) 1 := by
  simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r

theorem pois_mean (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ (n : ℝ) * (poissonMeasure r).real {n}) (r : ℝ) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have key : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 1} =
      (r : ℝ) * (poissonMeasure r).real {n} := pois_shift1 r
  simp_rw [key]
  simpa [mul_one] using (pois_one r).mul_left (r : ℝ)

theorem pois_fact2 (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ ((n : ℝ) * ((n : ℝ) - 1)) * (poissonMeasure r).real {n}) ((r : ℝ) ^ 2) := by
  apply (hasSum_nat_add_iff' 2).mp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_mul, zero_add, sub_self, mul_zero, sub_zero]
  have key : ∀ n : ℕ, (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * (poissonMeasure r).real {n + 2} =
      (r : ℝ) ^ 2 * (poissonMeasure r).real {n} := by
    intro n
    have : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    exact pois_shift2 r n
  simp_rw [key]
  simpa [mul_one] using (pois_one r).mul_left ((r : ℝ) ^ 2)

theorem pois_sq_sum (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ (n : ℝ) ^ 2 * (poissonMeasure r).real {n}) ((r : ℝ) ^ 2 + r) := by
  convert (pois_fact2 r).add (pois_mean r) using 1
  ext n; ring

theorem poisson_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r : ℝ≥0}
    (hX : HasLaw X ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) P) :
    Integrable (fun ω => X ω ^ 2) P ∧ ∫ ω, X ω ^ 2 ∂P = (r : ℝ) ^ 2 + r := by
  have hs := pois_sq_sum r
  simp only [poissonMeasure_real_singleton] at hs
  have hint : Integrable (fun x : ℝ => x ^ 2) ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) := by
    rw [integrable_map_measure (by fun_prop)
      (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).aemeasurable, integrable_poissonMeasure_iff]
    refine hs.summable.congr fun n => ?_
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, Nat.abs_cast]
    ring
  constructor
  · rw [← hX.map_eq] at hint
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).1 hint
  · have := hX.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
    simp only [Function.comp_def] at this
    rw [this, integral_map (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).aemeasurable
      (by fun_prop), integral_poissonMeasure]
    rw [← hs.tsum_eq]
    congr 1; ext n; simp [smul_eq_mul]; ring


/-! ### Increments of the routed arrivals and of the compensator -/

theorem sum_incr (c : ℕ → ℝ) (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    0 ≤ (∑ k ∈ Finset.Icc 1 b, c k) - ∑ k ∈ Finset.Icc 1 a, c k ∧
      (∑ k ∈ Finset.Icc 1 b, c k) - ∑ k ∈ Finset.Icc 1 a, c k ≤ (b : ℝ) - a := by
  have e : ∀ m : ℕ, Finset.Icc 1 m = Finset.Ioc 0 m := fun m => Finset.Icc_add_one_left_eq_Ioc 0 m
  rw [e, e, ← Finset.sum_Ioc_consecutive c (Nat.zero_le a) hab, add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg fun k _ => hc0 k, ?_⟩
  calc ∑ k ∈ Finset.Ioc a b, c k ≤ ∑ _k ∈ Finset.Ioc a b, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => hc1 k
    _ = (b : ℝ) - a := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hab]

theorem incr_A {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (i : Fin N) (ω : Ω)
    (hr : ∀ t : ℝ, 0 ≤ t → S.A n i ω t =
      routedCount (fun j => S.X n j ω) (S.A0 n ω) (fun k => S.θ n k ω) i t)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    0 ≤ S.A n i ω u - S.A n i ω s ∧ S.A n i ω u - S.A n i ω s ≤ S.A0 n ω u - S.A0 n ω s := by
  obtain ⟨-, hnat, hmono, -⟩ := S.A0_poisson n
  have hu : 0 ≤ u := hs.trans hsu
  obtain ⟨ks, hks⟩ := hnat ω s hs
  obtain ⟨ku, hku⟩ := hnat ω u hu
  have hle : ks ≤ ku := by
    have := hmono ω (Set.mem_Ici.2 hs) (Set.mem_Ici.2 hu) hsu
    rw [hks, hku] at this
    exact_mod_cast this
  rw [hr s hs, hr u hu]
  unfold routedCount
  rw [hks, hku, Nat.floor_natCast, Nat.floor_natCast]
  exact sum_incr _ (fun k => by split_ifs <;> norm_num) (fun k => by split_ifs <;> norm_num) hle

theorem incr_I {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (i : Fin N) (ω : Ω) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    0 ≤ (∫ x in (0 : ℝ)..u, S.p (rank (fun j => S.X n j ω x) i)) -
        ∫ x in (0 : ℝ)..s, S.p (rank (fun j => S.X n j ω x) i) ∧
      (∫ x in (0 : ℝ)..u, S.p (rank (fun j => S.X n j ω x) i)) -
        ∫ x in (0 : ℝ)..s, S.p (rank (fun j => S.X n j ω x) i) ≤ u - s := by
  have hu : 0 ≤ u := hs.trans hsu
  rw [intervalIntegral.integral_interval_sub_left (pint S n ω i 0 u le_rfl hu)
    (pint S n ω i 0 s le_rfl hs)]
  constructor
  · exact intervalIntegral.integral_nonneg hsu (fun x _ => S.p_nonneg _)
  · have := intervalIntegral.integral_mono_on hsu (pint S n ω i s u hs hu)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => p_le_one S _)
    simpa using this

/-! ### Measurability with respect to the history σ-algebras -/

theorem tuple_meas {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[historySigma S n t] (fun ω => ((fun i : Fin N => (S.E n i ω s, S.A n i ω s,
      S.D n i ω s, S.X n i ω s, S.T n i ω s)), S.A0 n ω s,
      (if 1 ≤ ⌊S.A0 n ω s⌋₊ then ((S.θ n ⌊S.A0 n ω s⌋₊ ω : ℕ) + 1) else 0 : ℕ))) := by
  refine Measurable.of_comap_le ?_
  unfold historySigma
  exact le_sup_of_le_right (le_iSup₂_of_le (f := fun (v : ℝ≥0) (_ : v ≤ t) =>
    MeasurableSpace.comap (fun ω => ((fun i : Fin N => (S.E n i ω v, S.A n i ω v,
      S.D n i ω v, S.X n i ω v, S.T n i ω v)), S.A0 n ω v,
      (if 1 ≤ ⌊S.A0 n ω v⌋₊ then ((S.θ n ⌊S.A0 n ω v⌋₊ ω : ℕ) + 1) else 0 : ℕ))) inferInstance)
    s hst le_rfl)

theorem A_hist {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (i : Fin N) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[historySigma S n t] (fun ω => S.A n i ω s) := by
  have h := tuple_meas S n hst
  exact (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply i).comp
    measurable_fst))).comp h

theorem X_hist {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (j : Fin N) {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[historySigma S n t] (fun ω => S.X n j ω s) := by
  have h := tuple_meas S n hst
  exact (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    ((measurable_pi_apply j).comp measurable_fst))))).comp h


theorem int_meas {α : Type*} [MeasurableSpace α] (f : α → ℝ → ℝ)
    (hf : Measurable (Function.uncurry f)) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun a => ∫ x in (0 : ℝ)..t, f a x) := by
  simp_rw [intervalIntegral.integral_of_le ht]
  exact (hf.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Set.Ioc 0 t))).measurable

theorem right_const (f : ℝ → ℝ) (hf : IsCadlag f) (hnat : ∀ w, 0 ≤ w → ∃ k : ℕ, f w = k)
    {x : ℝ} (hx : 0 ≤ x) : ∀ᶠ w in 𝓝[≥] x, f w = f x := by
  have hc : ContinuousWithinAt f (Set.Ici x) x := hf.1 x hx
  have h2 := (hc.tendsto.sub_const (f x)).abs
  simp only [sub_self, abs_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    self_mem_nhdsWithin] with w hw hwx
  obtain ⟨kw, hkw⟩ := hnat w (hx.trans hwx)
  obtain ⟨kx, hkx⟩ := hnat x hx
  rw [hkw, hkx] at hw ⊢
  by_contra hne
  have hne' : (kw : ℤ) - kx ≠ 0 := sub_ne_zero.2 (fun e => hne (by exact_mod_cast e))
  have h1 : (1 : ℝ) ≤ |(((kw : ℤ) - kx : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne'
  push_cast at h1
  linarith

theorem int_limit_meas {α : Type*} [MeasurableSpace α] (X : Fin N → α → ℝ → ℝ)
    (p : Fin N → ℝ) (i : Fin N) (τ : ℝ) (hτ : 0 ≤ τ)
    (hXm : ∀ j (v : ℝ), 0 ≤ v → v ≤ τ → Measurable (fun a => X j a v))
    (hcad : ∀ j a, IsCadlag (X j a)) (hnat : ∀ j a w, 0 ≤ w → ∃ k : ℕ, X j a w = k)
    (hp : ∀ r, 0 ≤ p r ∧ p r ≤ 1) :
    Measurable (fun a => ∫ x in (0 : ℝ)..τ, p (rank (fun j => X j a x) i)) := by
  set gr : ℕ → ℕ → ℝ := fun m k => min τ (((k : ℝ) + 1) / ((m : ℝ) + 1)) with hgr
  set hm : ℕ → α → ℝ → ℝ := fun m a x =>
    p (rank (fun j => X j a (gr m ⌊x * ((m : ℝ) + 1)⌋₊)) i) with hhm
  have hmeas : ∀ m, Measurable (Function.uncurry (hm m)) := by
    intro m
    have hG : Measurable (fun q : α × ℕ => p (rank (fun j => X j q.1 (gr m q.2)) i)) := by
      refine measurable_from_prod_countable_left fun k => ?_
      have hk0 : 0 ≤ gr m k := le_min hτ (by positivity)
      exact (measurable_of_countable p).comp ((meas_rank i).comp
        (measurable_pi_lambda _ fun j => hXm j _ hk0 (min_le_left _ _)))
    exact hG.comp (measurable_fst.prodMk (Nat.measurable_floor.comp
      (measurable_snd.mul_const _)))
  have hJm : ∀ m, Measurable (fun a => ∫ x in (0 : ℝ)..τ, hm m a x) :=
    fun m => int_meas _ (hmeas m) hτ
  refine measurable_of_tendsto_metrizable hJm (tendsto_pi_nhds.2 fun a => ?_)
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ τ := by
    rw [ae_iff]
    simp
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun m =>
      ((hmeas m).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun m => Eventually.of_forall fun x _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hp _).1]
    exact (hp _).2
  · filter_upwards [hne] with x hxτ hx
    rw [Set.uIoc_of_le hτ] at hx
    have hxlt : x < τ := lt_of_le_of_ne hx.2 hxτ
    have hx0 : 0 ≤ x := hx.1.le
    have hev : ∀ᶠ w in 𝓝[≥] x, ∀ j, X j a w = X j a x :=
      eventually_all.2 fun j => right_const _ (hcad j a) (hnat j a) hx0
    have hy_gt : ∀ m : ℕ, x < ((⌊x * ((m : ℝ) + 1)⌋₊ : ℝ) + 1) / ((m : ℝ) + 1) := by
      intro m
      rw [lt_div_iff₀ (by positivity)]
      exact Nat.lt_floor_add_one _
    have hy_le : ∀ m : ℕ, ((⌊x * ((m : ℝ) + 1)⌋₊ : ℝ) + 1) / ((m : ℝ) + 1) ≤
        x + 1 / ((m : ℝ) + 1) := by
      intro m
      rw [div_le_iff₀ (by positivity)]
      have := Nat.floor_le (show 0 ≤ x * ((m : ℝ) + 1) by positivity)
      have e : (x + 1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = x * ((m : ℝ) + 1) + 1 := by
        field_simp
      rw [e]; linarith
    have hy : Tendsto (fun m : ℕ => ((⌊x * ((m : ℝ) + 1)⌋₊ : ℝ) + 1) / ((m : ℝ) + 1)) atTop
        (𝓝 x) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun m => (hy_gt m).le) hy_le
      simpa using (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hgt : Tendsto (fun m : ℕ => gr m ⌊x * ((m : ℝ) + 1)⌋₊) atTop (𝓝[≥] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m =>
        le_min hxlt.le (hy_gt m).le⟩
      have := (tendsto_const_nhds (x := τ)).min hy
      rwa [min_eq_right hxlt.le] at this
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hgt.eventually hev] with m hm'
    simp only [hhm]
    congr 2
    funext j
    exact (hm' j).symm

end Aux_RankBasedSDI_l43m

open Aux_RankBasedSDI_l43m RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) (F : Filtration ℝ≥0 mΩ)
    (hF : ∀ t, F t = historySigma S n t) :
    Martingale (fun (t : ℝ≥0) ω => Mhat S n ω t i) F S.P := by
  have := S.isProbability
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (fun (t : ℝ≥0) ω => Mhat S 0 ω t i) = 0 := by
      funext t ω; simp [Mhat, Ahat, Phat]
    rw [h0]; exact martingale_zero ℝ F S.P
  set J : ℝ → Ω → ℝ := fun t ω => ∫ x in (0 : ℝ)..t, S.p (rank (fun j => S.X n j ω x) i)
    with hJ
  have hJm : ∀ t : ℝ≥0, Measurable[F t] (J t) := by
    intro t; rw [hF t]
    exact @int_limit_meas N Ω (historySigma S n t) (fun j ω v => S.X n j ω v) S.p i t t.2
      (fun j v hv0 hvt => X_hist S n j (s := ⟨v, hv0⟩) (t := t) hvt)
      (fun j ω => S.X_cadlag n j ω) (fun j ω w hw => S.X_nat n j ω w hw)
      (fun r => ⟨S.p_nonneg r, p_le_one S r⟩)
  have hAm : ∀ t : ℝ≥0, Measurable[F t] (fun ω => S.A n i ω t) := by
    intro t; rw [hF t]; exact A_hist S n i le_rfl
  have hMeq : ∀ (t : ℝ) ω, Mhat S n ω t i =
      S.A n i ω t / Real.sqrt n - ((S.lam0 n : ℝ) / Real.sqrt n) * J t ω := fun t ω => rfl
  have hMm : ∀ t : ℝ≥0, Measurable[F t] (fun ω => Mhat S n ω t i) := by
    intro t
    simp only [hMeq]
    exact ((hAm t).div_const _).sub ((hJm t).const_mul _)
  have hA0int : ∀ t : ℝ, 0 ≤ t → Integrable (fun ω => S.A0 n ω t) S.P := by
    intro t ht
    obtain ⟨hsq, -⟩ := poisson_sq ((S.A0_poisson n).2.2.2.2.2 0 t le_rfl ht)
    have h0 : ∀ ω, S.A0 n ω t - S.A0 n ω 0 = S.A0 n ω t := fun ω => by
      rw [(S.A0_poisson n).1 ω, sub_zero]
    simp only [h0] at hsq
    have haesm : AEStronglyMeasurable (fun ω => S.A0 n ω t) S.P :=
      (S.A0_measurable n t).aestronglyMeasurable
    exact ((memLp_two_iff_integrable_sq haesm).2 hsq).integrable one_le_two
  have hA0z : ∀ᵐ ω ∂S.P, S.A n i ω 0 = 0 := by
    filter_upwards [S.routing n i] with ω hr
    rw [hr 0 le_rfl]
    unfold routedCount
    rw [(S.A0_poisson n).1 ω, Nat.floor_zero]
    simp
  have hAint : ∀ t : ℝ, 0 ≤ t → Integrable (fun ω => S.A n i ω t) S.P := by
    intro t ht
    refine Integrable.mono' (hA0int t ht) (S.A_measurable n i t).aestronglyMeasurable ?_
    filter_upwards [S.routing n i, hA0z] with ω hr h2
    have h1 := incr_A S n i ω hr le_rfl ht
    rw [h2, sub_zero, (S.A0_poisson n).1 ω, sub_zero] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg h1.1]
    exact h1.2
  have hJb : ∀ t : ℝ, 0 ≤ t → ∀ ω, 0 ≤ J t ω ∧ J t ω ≤ t := by
    intro t ht ω
    have := incr_I S n i ω le_rfl ht
    simp only [intervalIntegral.integral_same, sub_zero] at this
    exact this
  have hJint : ∀ t : ℝ≥0, Integrable (J t) S.P := by
    intro t
    refine Integrable.mono' (integrable_const ((t : ℝ)))
      ((hJm t).mono (F.le t) le_rfl).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    obtain ⟨h1, h2⟩ := hJb t t.2 ω
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    exact h2
  have hMint : ∀ t : ℝ≥0, Integrable (fun ω => Mhat S n ω t i) S.P := by
    intro t
    simp only [hMeq]
    exact ((hAint t t.2).div_const _).sub ((hJint t).const_mul _)
  refine ⟨fun t => (hMm t).stronglyMeasurable, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hMint t)
    (fun B _ _ => (hMint s).integrableOn) (fun B hB _ => ?_)
    ((hMm s).stronglyMeasurable.aestronglyMeasurable)).symm
  have hB' : MeasurableSet[historySigma S n s] B := by rw [← hF s]; exact hB
  have hcomp := lemma_4_3_compensator S n i hst hB'
  have he : ∀ ω, J t ω - J s ω = ∫ v in (s : ℝ)..(t : ℝ), S.p (rank (fun j => S.X n j ω v) i) :=
    fun ω => intervalIntegral.integral_interval_sub_left (pint S n ω i 0 t le_rfl t.2)
      (pint S n ω i 0 s le_rfl s.2)
  have hsq : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hdiff : ∀ ω, Mhat S n ω t i - Mhat S n ω s i = ((S.A n i ω t - S.A n i ω s) -
      (S.lam0 n : ℝ) * ∫ v in (s : ℝ)..(t : ℝ), S.p (rank (fun j => S.X n j ω v) i)) /
        Real.sqrt n := by
    intro ω
    rw [hMeq, hMeq, ← he]
    field_simp
    ring
  have hI1 : Integrable (fun ω => S.A n i ω t - S.A n i ω s) S.P :=
    (hAint t t.2).sub (hAint s s.2)
  have hI2 : Integrable (fun ω => (S.lam0 n : ℝ) *
      ∫ v in (s : ℝ)..(t : ℝ), S.p (rank (fun j => S.X n j ω v) i)) S.P := by
    have : (fun ω => (S.lam0 n : ℝ) *
        ∫ v in (s : ℝ)..(t : ℝ), S.p (rank (fun j => S.X n j ω v) i)) =
        fun ω => (S.lam0 n : ℝ) * (J t ω - J s ω) := by
      funext ω; rw [he]
    rw [this]
    exact ((hJint t).sub (hJint s)).const_mul _
  have key : ∫ ω in B, (Mhat S n ω t i - Mhat S n ω s i) ∂S.P = 0 := by
    simp_rw [hdiff]
    rw [integral_div, integral_sub hI1.integrableOn hI2.integrableOn, hcomp, sub_self,
      zero_div]
  rw [integral_sub (hMint t).integrableOn (hMint s).integrableOn] at key
  linarith
