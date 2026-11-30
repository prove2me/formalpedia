-- Prove2me | solution 1 for FeinbergLiang.ACOE.KConvex_of_min_attained
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:17:01.090433+00:00
-- url     : https://prove2.me/submissions/f3bac830-d0d3-463d-befe-003e088f1b74

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal
open FeinbergLiang.ACOE

namespace FLA_BAS

theorem kc_le {K : ℝ} (hK : 0 ≤ K) {G : ℝ → ℝ} (hG : KConvex K G) {a z b : ℝ}
    (ha : a ≤ z) (hb : z ≤ b) (hab : a < b) (l : ℝ) (hl : z - a ≤ l * (b - a))
    (hbr : 0 ≤ G b - G a + K) : G z ≤ G a + l * (G b - G a + K) := by
  have hba : 0 < b - a := by linarith
  set μ := (z - a) / (b - a) with hμ
  have hμl : μ ≤ l := by rw [hμ, div_le_iff₀ hba]; linarith
  have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hba.le
  have key : G z ≤ G a + μ * (G b - G a + K) := by
    rcases eq_or_lt_of_le ha with h1 | h1
    · subst h1; simp [hμ]
    rcases eq_or_lt_of_le hb with h2 | h2
    · subst h2
      have : μ = 1 := by rw [hμ]; field_simp
      rw [this]; linarith
    have hμ1 : μ < 1 := by rw [hμ, div_lt_one hba]; linarith
    have hμpos : 0 < μ := div_pos (by linarith) hba
    have hz : (1 - μ) * a + μ * b = z := by
      rw [hμ]; field_simp; ring
    have := hG a b hab.le μ hμpos hμ1
    rw [hz] at this
    linarith
  calc G z ≤ G a + μ * (G b - G a + K) := key
    _ ≤ G a + l * (G b - G a + K) := by nlinarith

end FLA_BAS

open FLA_BAS in
theorem solution (K : ℝ) (hK : 0 ≤ K) (G f : ℝ → ℝ) (hG : KConvex K G)
    (hle : ∀ x, f x ≤ G x) (hleK : ∀ x y, x ≤ y → f x ≤ K + G y)
    (hatt : ∀ x, f x = G x ∨ ∃ y, x ≤ y ∧ f x = K + G y) : KConvex K f := by
  intro x0 x1 hx l hl0 hl1
  set xl := (1 - l) * x0 + l * x1 with hxl
  rcases eq_or_lt_of_le hx with he | hlt
  · subst he
    have : xl = x0 := by rw [hxl]; ring
    rw [this]; nlinarith
  have h0l : x0 < xl := by rw [hxl]; nlinarith
  have hl1' : xl < x1 := by rw [hxl]; nlinarith
  rcases hatt x1 with h1 | ⟨y1, hy1, h1⟩
  · -- f x1 = G x1
    rcases hatt x0 with h0 | ⟨y0, hy0, h0⟩
    · have := hG x0 x1 hx l hl0 hl1
      have := hle xl
      rw [h0, h1]; linarith
    · rcases le_or_gt xl y0 with hy | hy
      · have e1 := hleK xl y0 hy
        have e2 := hleK x0 x1 hx
        rw [← h0] at e1; rw [← h1] at e2
        nlinarith
      · have e2 := hleK x0 x1 hx
        rw [h0] at e2
        have hk := kc_le hK hG (a := y0) (b := x1) (le_of_lt hy) hl1'.le (by linarith) l
          (by rw [hxl]; nlinarith) (by linarith)
        have := hle xl
        rw [h0, h1]; nlinarith
  · -- f x1 = K + G y1
    rcases hatt x0 with h0 | ⟨y0, hy0, h0⟩
    · have e2 := hleK x0 y1 (by linarith)
      rw [h0] at e2
      have hk := kc_le hK hG (a := x0) (b := y1) h0l.le (by linarith) (by linarith) l
        (by rw [hxl]; nlinarith) (by linarith)
      have := hle xl
      rw [h0, h1]; nlinarith
    · rcases le_or_gt xl y0 with hy | hy
      · have e1 := hleK xl y0 hy
        have e2 := hleK xl y1 (by linarith)
        rw [← h0] at e1; rw [← h1] at e2
        nlinarith
      · have e2 := hleK x0 y1 (by linarith)
        rw [h0] at e2
        have hk := kc_le hK hG (a := y0) (b := y1) (le_of_lt hy) (by linarith) (by linarith) l
          (by rw [hxl]; nlinarith) (by linarith)
        have := hle xl
        rw [h0, h1]; nlinarith
