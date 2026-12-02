-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_5_1_nChoice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:44:43.102887+00:00
-- url     : https://prove2.me/submissions/b18ac686-77c0-41f2-bdd8-56acd57328e2

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes
import Theorems.hex_2e.hex_0a.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_choice_of_n

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

open PowerOfDUniversality.Diffusion

theorem solution (d : ℕ → ℕ)
    (hd : Tendsto (fun N : ℕ => (d N : ℝ) / (Real.sqrt N * Real.log N)) atTop atTop) :
    Tendsto (fun N : ℕ => (nChoice d N : ℝ) / Real.sqrt N) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => Real.sqrt N * (1 - (nChoice d N : ℝ) / N) ^ d N) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := proposition_5_1_choice_of_n d hd
  have hsq : Tendsto (fun N : ℕ => 1 / Real.sqrt N) atTop (𝓝 0) := by
    have : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h2 := this.inv_tendsto_atTop
    refine h2.congr' (Eventually.of_forall fun N => ?_)
    simp [one_div]
  have hev : ∀ᶠ N : ℕ in atTop, 4 ≤ N ∧ 1 ≤ (d N : ℝ) / (Real.sqrt N * Real.log N) :=
    (eventually_ge_atTop 4).and (hd.eventually_ge_atTop 1)
  -- basic facts for large N
  have facts : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) ∧ 0 < Real.sqrt N ∧
      0 ≤ (N : ℝ) * Real.log N / d N ∧ (N : ℝ) * Real.log N / d N ≤ Real.sqrt N ∧
      Real.sqrt N + 1 ≤ N := by
    filter_upwards [hev] with N ⟨hN4, hge⟩
    have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hdpos : (0 : ℝ) < d N := by
      by_contra h
      push Not at h
      have : (d N : ℝ) / (Real.sqrt N * Real.log N) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    refine ⟨hN, hs, by positivity, ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)] at hge
      rw [div_le_iff₀ hdpos]
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
      nlinarith
    · have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN4
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
      have h2 : 2 ≤ Real.sqrt N := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt h4
      nlinarith
  constructor
  · -- 0 ≤ ⌈x⌉/√N ≤ x/√N + 1/√N
    have hup : Tendsto (fun N : ℕ => ((N : ℝ) * Real.log N / d N) / Real.sqrt N + 1 / Real.sqrt N)
        atTop (𝓝 0) := by simpa using h1.add hsq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · exact Eventually.of_forall fun N => by positivity
    · filter_upwards [facts] with N ⟨hN, hs, hx0, _, _⟩
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hs.le
      unfold nChoice
      exact (Nat.ceil_lt_add_one hx0).le
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [facts] with N ⟨hN, hs, hx0, hxs, hsN⟩
      have hc : (nChoice d N : ℝ) ≤ N := by
        unfold nChoice
        have := Nat.ceil_lt_add_one hx0
        linarith
      have : 0 ≤ 1 - (nChoice d N : ℝ) / N := by
        rw [sub_nonneg, div_le_one hN]; exact hc
      positivity
    · filter_upwards [facts] with N ⟨hN, hs, hx0, hxs, hsN⟩
      have hc : (nChoice d N : ℝ) ≤ N := by
        unfold nChoice
        have := Nat.ceil_lt_add_one hx0
        linarith
      have h0 : 0 ≤ 1 - (nChoice d N : ℝ) / N := by
        rw [sub_nonneg, div_le_one hN]; exact hc
      apply mul_le_mul_of_nonneg_left _ hs.le
      apply pow_le_pow_left₀ h0
      have : (N : ℝ) * Real.log N / d N ≤ nChoice d N := by
        unfold nChoice; exact Nat.le_ceil _
      have : (N : ℝ) * Real.log N / d N / N ≤ (nChoice d N : ℝ) / N :=
        div_le_div_of_nonneg_right this hN.le
      linarith
