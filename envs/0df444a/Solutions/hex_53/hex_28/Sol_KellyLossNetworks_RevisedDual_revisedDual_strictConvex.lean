-- Prove2me | solution 1 for KellyLossNetworks.RevisedDual.revisedDual_strictConvex
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-07T10:07:30.228487+00:00
-- url     : https://prove2.me/submissions/d2725a21-88dd-433b-b936-7cf104b36350

import Mathlib
import Definitions.hex_44.hex_02.Def_KellyStochasticNetworks_Erlang
import Definitions.hex_87.hex_39.Def_KellyLossNetworks_RevisedDual_Problem
import Theorems.hex_79.hex_b4.Thm_KellyLossNetworks_RevisedDual_utilization_strictMono

namespace StrictConvexAux

/-- The integral of a function strictly increasing on `[0, ∞)` is strictly convex there. -/
theorem strictConvex_integral (u : ℝ → ℝ) (hu : StrictMonoOn u (Set.Ici 0)) :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y : ℝ => ∫ z in (0 : ℝ)..y, u z) := by
  have hint : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → IntervalIntegrable u MeasureTheory.volume p q := by
    intro p q hp hq
    apply MonotoneOn.intervalIntegrable
    apply hu.monotoneOn.mono
    intro z hz
    rcases Set.mem_uIcc.mp hz with h | h
    · exact Set.mem_Ici.mpr (le_trans hp h.1)
    · exact Set.mem_Ici.mpr (le_trans hq h.1)
  -- key inequality for x < y
  have key : ∀ x y a b : ℝ, 0 ≤ x → x < y → 0 < a → 0 < b → a + b = 1 →
      (∫ z in (0 : ℝ)..(a * x + b * y), u z) <
        a * (∫ z in (0 : ℝ)..x, u z) + b * (∫ z in (0 : ℝ)..y, u z) := by
    intro x y a b hx hxy ha hb hab
    set m := a * x + b * y with hm
    have hxm : x < m := by
      have : m - x = b * (y - x) := by rw [hm]; linear_combination x * hab
      nlinarith
    have hmy : m < y := by
      have : y - m = a * (y - x) := by rw [hm]; linear_combination (-y) * hab
      nlinarith
    have hm0 : 0 ≤ m := by linarith
    have hy0 : 0 ≤ y := by linarith
    set m' := (m + y) / 2 with hm'
    have hmm' : m < m' := by rw [hm']; linarith
    have hm'y : m' < y := by rw [hm']; linarith
    have hm'0 : 0 ≤ m' := by linarith
    -- ∫_x^m u ≤ (m - x) u(m)
    have h1 : (∫ z in x..m, u z) ≤ (m - x) * u m := by
      have := intervalIntegral.integral_mono_on hxm.le (hint x m hx hm0)
        (intervalIntegrable_const (c := u m)) (fun z hz => hu.monotoneOn
          (Set.mem_Ici.mpr (le_trans hx hz.1)) (Set.mem_Ici.mpr hm0) hz.2)
      simpa using this
    -- ∫_m^{m'} u ≥ (m' - m) u(m)
    have h2 : (m' - m) * u m ≤ ∫ z in m..m', u z := by
      have := intervalIntegral.integral_mono_on hmm'.le
        (intervalIntegrable_const (c := u m)) (hint m m' hm0 hm'0) (fun z hz => hu.monotoneOn
          (Set.mem_Ici.mpr hm0) (Set.mem_Ici.mpr (le_trans hm0 hz.1)) hz.1)
      simpa using this
    have h3 : (y - m') * u m' ≤ ∫ z in m'..y, u z := by
      have := intervalIntegral.integral_mono_on hm'y.le
        (intervalIntegrable_const (c := u m')) (hint m' y hm'0 hy0) (fun z hz => hu.monotoneOn
          (Set.mem_Ici.mpr hm'0) (Set.mem_Ici.mpr (le_trans hm'0 hz.1)) hz.1)
      simpa using this
    have h4 : u m < u m' := hu (Set.mem_Ici.mpr hm0) (Set.mem_Ici.mpr hm'0) hmm'
    have hsplit1 : (∫ z in (0 : ℝ)..m, u z) = (∫ z in (0 : ℝ)..x, u z) + ∫ z in x..m, u z :=
      (intervalIntegral.integral_add_adjacent_intervals (hint 0 x le_rfl hx) (hint x m hx hm0)).symm
    have hsplit2 : (∫ z in (0 : ℝ)..y, u z) =
        (∫ z in (0 : ℝ)..m, u z) + ((∫ z in m..m', u z) + ∫ z in m'..y, u z) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint m m' hm0 hm'0) (hint m' y hm'0 hy0),
        intervalIntegral.integral_add_adjacent_intervals (hint 0 m le_rfl hm0) (hint m y hm0 hy0)]
    -- b(y - m) = a(m - x) = ab(y - x)
    have hbal : b * (y - m) = a * (m - x) := by rw [hm]; linear_combination (-(b * y + a * x)) * hab
    have hstrict : b * ((y - m) * u m) < b * ((∫ z in m..m', u z) + ∫ z in m'..y, u z) := by
      apply mul_lt_mul_of_pos_left _ hb
      have : (y - m') * u m < (y - m') * u m' := mul_lt_mul_of_pos_left h4 (by linarith)
      have : (y - m) * u m = (m' - m) * u m + (y - m') * u m := by ring
      linarith
    have hle : a * (∫ z in x..m, u z) ≤ a * ((m - x) * u m) := mul_le_mul_of_nonneg_left h1 ha.le
    rw [hsplit2, hsplit1]
    have : b * ((y - m) * u m) = a * ((m - x) * u m) := by rw [← mul_assoc, hbal, mul_assoc]
    have e1 : a * (∫ z in (0 : ℝ)..x, u z) + b * (∫ z in (0 : ℝ)..x, u z) =
        ∫ z in (0 : ℝ)..x, u z := by rw [← add_mul, hab, one_mul]
    have e2 : a * (∫ z in x..m, u z) + b * (∫ z in x..m, u z) =
        ∫ z in x..m, u z := by rw [← add_mul, hab, one_mul]
    linarith
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [smul_eq_mul]
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x y a b hx h ha hb hab
  · have := key y x b a hy h hb ha (by linarith)
    rw [add_comm (b * y), add_comm (b * _)] at this
    exact this

end StrictConvexAux

open StrictConvexAux KellyLossNetworks.RevisedDual in
theorem solution {J R : ℕ} (A : Fin J → Fin R → ℕ) (ν : Fin R → ℝ)
    (C : Fin J → ℕ) (hν : ∀ r, 0 < ν r) (hC : ∀ j, 1 ≤ C j) :
    (∀ c : ℕ, 1 ≤ c →
      StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y : ℝ => ∫ z in (0 : ℝ)..y, U z c)) ∧
    StrictConvexOn ℝ {y : Fin J → ℝ | ∀ j, 0 ≤ y j} (revisedDualObjective A ν C) := by
  have hF : ∀ c : ℕ, 1 ≤ c →
      StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y : ℝ => ∫ z in (0 : ℝ)..y, U z c) :=
    fun c hc => strictConvex_integral _ (utilization_strictMono c hc)
  refine ⟨hF, ?_⟩
  set K : Set (Fin J → ℝ) := {y | ∀ j, 0 ≤ y j} with hK
  have hKc : Convex ℝ K := by
    intro x hx y hy a b ha hb hab j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx j; have := hy j
    positivity
  -- first term: convex
  have hT : ConvexOn ℝ K (fun y : Fin J → ℝ => ∑ r, ν r * Real.exp (-∑ j, y j * (A j r : ℝ))) := by
    refine ⟨hKc, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    have hlin : -∑ j, (a • x + b • y) j * (A j r : ℝ) =
        a * (-∑ j, x j * (A j r : ℝ)) + b * (-∑ j, y j * (A j r : ℝ)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum]
      ring
    rw [hlin]
    have hc := convexOn_exp.2 (Set.mem_univ (-∑ j, x j * (A j r : ℝ)))
      (Set.mem_univ (-∑ j, y j * (A j r : ℝ))) ha hb hab
    simp only [smul_eq_mul] at hc
    have := mul_le_mul_of_nonneg_left hc (hν r).le
    linarith
  -- second term: strictly convex
  have hS : StrictConvexOn ℝ K (fun y : Fin J → ℝ => ∑ j, ∫ z in (0 : ℝ)..(y j), U z (C j)) := by
    refine ⟨hKc, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    obtain ⟨j0, hj0⟩ : ∃ j, x j ≠ y j := by
      by_contra h; push Not at h; exact hxy (funext h)
    apply Finset.sum_lt_sum
    · intro j _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : x j = y j
      · rw [hj, ← add_mul, hab, one_mul, ← add_mul, hab, one_mul]
      · have := (hF (C j) (hC j)).2 (Set.mem_Ici.mpr (hx j)) (Set.mem_Ici.mpr (hy j)) hj ha hb hab
        simp only [smul_eq_mul] at this
        exact this.le
    · refine ⟨j0, Finset.mem_univ _, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := (hF (C j0) (hC j0)).2 (Set.mem_Ici.mpr (hx j0)) (Set.mem_Ici.mpr (hy j0)) hj0 ha hb hab
      simp only [smul_eq_mul] at this
      exact this
  have := hT.add_strictConvexOn hS
  unfold revisedDualObjective
  exact this
