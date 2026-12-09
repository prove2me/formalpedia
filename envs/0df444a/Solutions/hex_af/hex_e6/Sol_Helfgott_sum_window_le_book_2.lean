-- Prove2me | solution 2 for Helfgott.sum_window_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T10:10:22.412692+00:00
-- url     : https://prove2.me/submissions/d1536b06-57b5-4e08-84a5-6da55ef713c9

import Mathlib
import Theorems.hex_ed.hex_20.Thm_Helfgott_norm_le_sobolev_book
open Complex MeasureTheory Set Filter
open scoped Real

theorem solution {S : Finset ℂ} (m : ℂ → ℝ) (hm : ∀ u ∈ S, 0 ≤ m u) {h T0 Z : ℝ} (hh : 0 < h)
    (J : ℕ) (hJ : T0 < J * h) (hS : ∀ u ∈ S, |u.im| ≤ T0) (_hZ0 : 0 ≤ Z)
    (hZ : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => (⌊u.im / h⌋ + J).toNat = k), m u ≤ Z)
    {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    ∑ u ∈ S, m u * ‖f u.im‖ ≤
      Z * ((1 / h) * (∫ t in (-(J * h))..(J * h), ‖f t‖) + ∫ t in (-(J * h))..(J * h), ‖f' t‖) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  set idx : ℂ → ℕ := fun u => (⌊u.im / h⌋ + J).toNat with hidx
  set a : ℕ → ℝ := fun k => ((k : ℝ) - J) * h with ha
  set W : ℕ → ℝ := fun k => (1 / h) * (∫ t in a k..a (k + 1), ‖f t‖) + ∫ t in a k..a (k + 1), ‖f' t‖
    with hW
  have hW0 : ∀ k, 0 ≤ W k := by
    intro k
    have hak : a k ≤ a (k + 1) := by simp only [ha]; push_cast; nlinarith
    have i1 := intervalIntegral.integral_nonneg (μ := volume) hak fun t _ => norm_nonneg (f t)
    have i2 := intervalIntegral.integral_nonneg (μ := volume) hak fun t _ => norm_nonneg (f' t)
    simp only [hW]; positivity
  -- each zero lies in its window
  have hwin : ∀ u ∈ S, idx u < 2 * J ∧ u.im ∈ Icc (a (idx u)) (a (idx u + 1)) := by
    intro u hu
    have hb := abs_le.1 (hS u hu)
    have hT0h : T0 / h < J := by rw [div_lt_iff₀ hh]; exact hJ
    have hl : -(J : ℝ) < u.im / h := by
      rw [lt_div_iff₀ hh]; linarith
    have hr : u.im / h < J := lt_of_le_of_lt (div_le_div_of_nonneg_right hb.2 hh.le) hT0h
    have hfl1 : -(J : ℤ) ≤ ⌊u.im / h⌋ := by
      rw [Int.le_floor]; push_cast; linarith
    have hfl2 : ⌊u.im / h⌋ < J := by
      rw [Int.floor_lt]; push_cast; exact hr
    have hnn : 0 ≤ ⌊u.im / h⌋ + J := by linarith
    have hk : ((idx u : ℕ) : ℤ) = ⌊u.im / h⌋ + J := Int.toNat_of_nonneg hnn
    have hkR : ((idx u : ℕ) : ℝ) = (⌊u.im / h⌋ : ℝ) + J := by exact_mod_cast hk
    refine ⟨by omega, ?_, ?_⟩
    · simp only [ha]; rw [hkR]
      have := Int.floor_le (u.im / h)
      have : (⌊u.im / h⌋ : ℝ) * h ≤ u.im := by rwa [le_div_iff₀ hh] at this
      nlinarith
    · simp only [ha]; push_cast; rw [hkR]
      have := Int.lt_floor_add_one (u.im / h)
      have : u.im < ((⌊u.im / h⌋ : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at this
      nlinarith
  have hpt : ∀ u ∈ S, ‖f u.im‖ ≤ W (idx u) := by
    intro u hu
    have h1 := Helfgott.norm_le_sobolev_book hf hf' (a := a (idx u)) (b := a (idx u + 1))
      (by simp only [ha]; push_cast; nlinarith) (hwin u hu).2
    have e : a (idx u + 1) - a (idx u) = h := by simp only [ha]; push_cast; ring
    rw [e] at h1
    exact h1
  calc ∑ u ∈ S, m u * ‖f u.im‖ ≤ ∑ u ∈ S, m u * W (idx u) :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hpt u hu) (hm u hu)
    _ = ∑ k ∈ Finset.range (2 * J), ∑ u ∈ S.filter (fun u => idx u = k), m u * W (idx u) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_range.2 (hwin u hu).1) _).symm
    _ = ∑ k ∈ Finset.range (2 * J), W k * ∑ u ∈ S.filter (fun u => idx u = k), m u := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.1 hu).2]; ring
    _ ≤ ∑ k ∈ Finset.range (2 * J), W k * Z :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hZ k) (hW0 k)
    _ = Z * ∑ k ∈ Finset.range (2 * J), W k := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
        congr 1
        simp only [hW]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hfc.norm.intervalIntegrable _ _),
          intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hf'.norm.intervalIntegrable _ _)]
        simp only [ha]; push_cast
        congr 3 <;> ring
