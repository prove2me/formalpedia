-- Prove2me | solution 1 for BramsonQueueing.Instability.departure_rate_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:14:05.71318+00:00
-- url     : https://prove2.me/submissions/5b250d85-3b8d-4305-965a-2098417ae508

import Mathlib
import Definitions.hex_90.hex_f2.Def_BramsonQueueing_Instability_LuKumarRun
import Theorems.hex_25.hex_20.Thm_BramsonQueueing_Instability_no_simultaneous_service
import Theorems.hex_88.hex_14.Thm_BramsonQueueing_Instability_service_strong_law

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open BramsonQueueing.Instability

namespace BQ2_DRB

lemma serviceRate_cases (z : Fin 4 → ℕ) (k : Fin 4) :
    serviceRate z k = 0 ∨ serviceRate z k = 1 := by
  unfold serviceRate; split_ifs <;> simp

lemma serviceRate_le_one (z : Fin 4 → ℕ) (k : Fin 4) : serviceRate z k ≤ 1 := by
  rcases serviceRate_cases z k with h | h <;> rw [h] <;> norm_num

lemma serviceRate_nonneg (z : Fin 4 → ℕ) (k : Fin 4) : 0 ≤ serviceRate z k := by
  rcases serviceRate_cases z k with h | h <;> rw [h] <;> norm_num

lemma rate_meas {Ω : Type*} [MeasureSpace Ω] {d : LuKumarParameters} {p : LuKumarPrimitives Ω d}
    {z₀ : Fin 4 → ℕ} (r : LuKumarRun p z₀) (ω : Ω) (k : Fin 4) :
    Measurable (fun s : ℝ => serviceRate (r.Z s ω) k) := by
  have h1 : Measurable (fun s : ℝ => r.Z s ω) :=
    r.queue_measurable.comp (measurable_id.prodMk measurable_const)
  exact (measurable_of_countable (fun z : Fin 4 → ℕ => serviceRate z k)).comp h1

lemma rate_ii {Ω : Type*} [MeasureSpace Ω] {d : LuKumarParameters} {p : LuKumarPrimitives Ω d}
    {z₀ : Fin 4 → ℕ} (r : LuKumarRun p z₀) (ω : Ω) (k : Fin 4) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => serviceRate (r.Z s ω) k) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => (1:ℝ)) intervalIntegrable_const
    (rate_meas r ω k).aestronglyMeasurable ?_
  refine Eventually.of_forall (fun s => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (serviceRate_nonneg _ _)]
  exact serviceRate_le_one _ _

lemma key (f : ℕ → ℝ) (M B T0 : ℝ) (hM : 0 < M)
    (hf : Tendsto (fun n : ℕ => f n / n) atTop (nhds M)) (c : ℝ → ℕ)
    (hc : ∀ t, T0 ≤ t → f (c t) ≤ t + B) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → 0 < t →
      (c t : ℝ) / t ≤ 1 / M + ε := by
  intro ε hε
  set L : ℝ := 1 / (1 / M + ε / 2) with hLdef
  have hpos : 0 < 1 / M + ε / 2 := by positivity
  have hL0 : 0 < L := by positivity
  have hLM : L < M := by
    rw [hLdef, div_lt_iff₀ hpos]
    have : M * (1 / M) = 1 := by field_simp
    nlinarith
  have hev : ∀ᶠ n : ℕ in atTop, L < f n / n := hf.eventually (lt_mem_nhds hLM)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨max (max T0 0) (max ((N + 1 : ℝ) / ε) (2 * |B| / (L * ε) + 1)), by positivity, ?_⟩
  intro t ht htpos
  have hT0 : T0 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have hTN : (N + 1 : ℝ) / ε ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have hTB : 2 * |B| / (L * ε) + 1 ≤ t :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have hinvL : 1 / L = 1 / M + ε / 2 := by rw [hLdef]; field_simp
  by_cases hcn : c t < N + 1
  · have h1 : (c t : ℝ) ≤ N + 1 := by exact_mod_cast hcn.le
    have h2 : (N + 1 : ℝ) ≤ ε * t := by
      rw [div_le_iff₀ hε] at hTN; linarith
    rw [div_le_iff₀ htpos]
    have : 0 ≤ 1 / M * t := by positivity
    nlinarith
  · push Not at hcn
    have hcN : N ≤ c t := by omega
    have hcpos : (0 : ℝ) < c t := by exact_mod_cast (by omega : 0 < c t)
    have h1 := hN (c t) hcN
    rw [lt_div_iff₀ hcpos] at h1
    have h2 := hc t hT0

    have h3 : L * (c t : ℝ) < t + |B| := by
      have := le_abs_self B; linarith
    have hB : 2 * |B| ≤ L * ε * t := by
      have hLe : 0 < L * ε := by positivity
      have : 2 * |B| / (L * ε) ≤ t := by linarith
      rw [div_le_iff₀ hLe] at this; linarith
    rw [div_le_iff₀ htpos]

    have h4 : (c t : ℝ) ≤ t * (1 / L) + |B| * (1 / L) := by
      have : (c t : ℝ) * L ≤ t + |B| := by linarith
      have hL' : (c t : ℝ) ≤ (t + |B|) / L := by rw [le_div_iff₀ hL0]; linarith
      calc (c t : ℝ) ≤ (t + |B|) / L := hL'
        _ = t * (1 / L) + |B| * (1 / L) := by ring
    have h5 : |B| * (1 / L) ≤ ε / 2 * t := by
      rw [mul_one_div, div_le_iff₀ hL0]; nlinarith
    rw [hinvL] at h4 h5
    linarith

lemma sub_tendsto (g : ℕ → ℝ) (m : ℝ) (K : ℕ)
    (hg : Tendsto (fun n : ℕ => g n / n) atTop (nhds m)) :
    Tendsto (fun n : ℕ => g (n - K) / n) atTop (nhds m) := by
  have hA : Tendsto (fun n : ℕ => g (n - K) / ((n - K : ℕ) : ℝ)) atTop (nhds m) :=
    hg.comp (tendsto_sub_atTop_nat K)
  have hB : Tendsto (fun n : ℕ => (1 : ℝ) - (K : ℝ) / n) atTop (nhds 1) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (K : ℝ)).const_sub (1 : ℝ)
    simpa using this
  have hC := hA.mul hB
  rw [mul_one] at hC
  refine hC.congr' ?_
  filter_upwards [eventually_ge_atTop (K + 1)] with n hn
  have hnK : ((n - K : ℕ) : ℝ) = (n : ℝ) - K := by
    rw [Nat.cast_sub (by omega)]
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact this.ne'
  have hnK0 : (n : ℝ) - K ≠ 0 := by
    have : (K : ℝ) + 1 ≤ n := by exact_mod_cast hn
    intro h; linarith
  simp only [hnK]
  field_simp

end BQ2_DRB

open BQ2_DRB in
theorem solution {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {d : LuKumarParameters} {p : LuKumarPrimitives Ω d}
    {z₀ : Fin 4 → ℕ} (r : LuKumarRun p z₀) :
    ∀ᵐ ω, ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
      ∀ t : ℝ, T ≤ t → 0 < t →
        (departures r.toQueueingPaths t ω : ℝ) / t ≤ 1 / (d.m 1 + d.m 3) + ε := by
  filter_upwards [no_simultaneous_service r, r.dynamics, service_strong_law p 1,
    service_strong_law p 3, p.service_positive] with ω hsep hdyn hS1 hS3 hV
  obtain ⟨hfin, hns⟩ := hsep
  obtain ⟨-, -, -, -, hcons, hclk⟩ := hdyn
  set τ : ℝ := (tauZero r ω).toReal with hτ
  have hτ0 : 0 ≤ τ := ENNReal.toReal_nonneg
  have hτeq : ENNReal.ofReal τ = tauZero r ω := ENNReal.ofReal_toReal hfin.ne

  have hmono : ∀ k, Monotone (fun n => serviceSum p k n ω) := by
    intro k a b hab
    unfold serviceSum
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      (fun i _ _ => (hV k i).le)
  set K : ℕ := z₀ 2 + z₀ 3

  have halloc : ∀ t : ℝ, τ ≤ t →
      allocatedTime r.toQueueingPaths 1 t ω + allocatedTime r.toQueueingPaths 3 t ω ≤ t + τ := by
    intro t ht
    unfold allocatedTime
    rw [← intervalIntegral.integral_add (rate_ii r ω 1 0 t) (rate_ii r ω 3 0 t)]
    have hii : ∀ a b : ℝ, IntervalIntegrable
        (fun s => serviceRate (r.Z s ω) 1 + serviceRate (r.Z s ω) 3) volume a b :=
      fun a b => (rate_ii r ω 1 a b).add (rate_ii r ω 3 a b)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 τ) (hii τ t)]
    have hA : ∫ s in (0:ℝ)..τ, (serviceRate (r.Z s ω) 1 + serviceRate (r.Z s ω) 3) ≤
        ∫ s in (0:ℝ)..τ, (2:ℝ) := by
      apply intervalIntegral.integral_mono_on hτ0 (hii 0 τ) intervalIntegrable_const
      intro s _
      have := serviceRate_le_one (r.Z s ω) 1
      have := serviceRate_le_one (r.Z s ω) 3
      linarith
    have hB : ∫ s in τ..t, (serviceRate (r.Z s ω) 1 + serviceRate (r.Z s ω) 3) ≤
        ∫ s in τ..t, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on ht (hii τ t) intervalIntegrable_const
      intro s hs
      have hs0 : 0 ≤ s := le_trans hτ0 hs.1
      have hle : tauZero r ω ≤ ENNReal.ofReal s := by
        rw [← hτeq]; exact ENNReal.ofReal_le_ofReal hs.1
      have hn := hns s hs0 hle
      rcases serviceRate_cases (r.Z s ω) 1 with h1 | h1 <;>
        rcases serviceRate_cases (r.Z s ω) 3 with h3 | h3 <;> rw [h1, h3] <;> norm_num
      exact hn ⟨by rw [h1]; norm_num, by rw [h3]; norm_num⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hA hB
    linarith

  have hcount : ∀ t : ℝ, τ ≤ t →
      serviceSum p 1 (r.C 3 t ω - K) ω + serviceSum p 3 (r.C 3 t ω) ω ≤ t + τ := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hτ0 ht
    have hc2 := hcons t ht0 2
    have hc3 := hcons t ht0 3
    have e2 : classArrivals p r.toQueueingPaths 2 t ω = r.C 1 t ω := rfl
    have e3 : classArrivals p r.toQueueingPaths 3 t ω = r.C 2 t ω := rfl
    rw [e2] at hc2
    rw [e3] at hc3
    have hle : r.C 3 t ω - K ≤ r.C 1 t ω := by
      simp only [K]; omega
    have h1 := hmono 1 hle
    have := (hclk t ht0 1).1
    have := (hclk t ht0 3).1
    have := halloc t ht
    simp only at h1
    linarith
  have hM : 0 < d.m 1 + d.m 3 := by
    have := d.m_pos 1; have := d.m_pos 3; linarith
  have hf : Tendsto (fun n : ℕ =>
      (serviceSum p 1 (n - K) ω + serviceSum p 3 n ω) / n) atTop (nhds (d.m 1 + d.m 3)) := by
    have := (sub_tendsto (fun n => serviceSum p 1 n ω) (d.m 1) K hS1).add hS3
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp only [add_div]
  have := key (fun n => serviceSum p 1 (n - K) ω + serviceSum p 3 n ω) (d.m 1 + d.m 3) τ τ hM hf
    (fun t => r.C 3 t ω) (fun t ht => hcount t ht)
  exact this
