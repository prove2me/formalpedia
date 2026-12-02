-- Prove2me | solution 1 for Besicovitch.exists_fourChildren_split_of_routing_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:55:03.252129+00:00
-- url     : https://prove2.me/submissions/62c27d05-3ebc-4512-a8b7-1e2463451dd3

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_42.hex_9e.Def_Besicovitch_SixPoint_FourChildren

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
namespace Besicovitch
theorem _root_.solution
    {L M T B11 B12 B21 B22 : ℝ} (hL : L ≤ 2) (hM : M ≤ 2)
    (h11 : L + M + B11 - 2 ≤ T) (h12 : L + M + B12 - 2 ≤ T)
    (h21 : L + M + B21 - 2 ≤ T) (h22 : L + M + B22 - 2 ≤ T)
    (hrow1 : L + M + L - 2 + B11 + B12 ≤ 2 * T)
    (hrow2 : L + M + L - 2 + B21 + B22 ≤ 2 * T)
    (hcolumn1 : L + M + M - 2 + B11 + B21 ≤ 2 * T)
    (hcolumn2 : L + M + M - 2 + B12 + B22 ≤ 2 * T)
    (hmatching1 : L + M + B11 + B22 ≤ 2 * T)
    (hmatching2 : L + M + B12 + B21 ≤ 2 * T) :
    ∃ x y : ℝ, L - 1 ≤ x ∧ x ≤ 1 ∧ M - 1 ≤ y ∧ y ≤ 1 ∧
      B11 + x + y ≤ T ∧ B12 + x + (M - y) ≤ T ∧
      B21 + (L - x) + y ≤ T ∧ B22 + (L - x) + (M - y) ≤ T := by
  let lower1 := M - 1 - T + B21 + L
  let lower2 := B22 + (L + M) - T - 1
  let lower3 := (B21 + B22 + (L + M) + L - 2 * T) / 2
  let x := max (L - 1) (max lower1 (max lower2 lower3))
  have hx_lower : L - 1 ≤ x := by
    exact le_max_left _ _
  have hlower1 : lower1 ≤ x := by
    exact le_max_of_le_right (le_max_left _ _)
  have hlower2 : lower2 ≤ x := by
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hlower3 : lower3 ≤ x := by
    exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  dsimp only [lower1] at hlower1
  dsimp only [lower2] at hlower2
  dsimp only [lower3] at hlower3
  have hx_upper : x ≤ 1 := by
    simp only [x, lower1, lower2, lower3, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hx_upper1 : x ≤ T - B11 - M + 1 := by
    simp only [x, lower1, lower2, lower3, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hx_upper2 : x ≤ T - B12 - M + 1 := by
    simp only [x, lower1, lower2, lower3, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hx_upper3' : x ≤ (2 * T - B11 - B12 - M) / 2 := by
    simp only [x, lower1, lower2, lower3, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hx_upper3 : 2 * x ≤ 2 * T - B11 - B12 - M := by
    linarith
  let lowerY1 := B12 + x + M - T
  let lowerY2 := B22 + (L + M) - x - T
  let y := max (M - 1) (max lowerY1 lowerY2)
  have hy_lower : M - 1 ≤ y := le_max_left _ _
  have hlowerY1 : lowerY1 ≤ y := le_max_of_le_right (le_max_left _ _)
  have hlowerY2 : lowerY2 ≤ y := le_max_of_le_right (le_max_right _ _)
  dsimp only [lowerY1] at hlowerY1
  dsimp only [lowerY2] at hlowerY2
  have hy_upper : y ≤ 1 := by
    simp only [y, lowerY1, lowerY2, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hy_upper1 : y ≤ T - B11 - x := by
    simp only [y, lowerY1, lowerY2, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hy_upper2 : y ≤ T - B21 - L + x := by
    simp only [y, lowerY1, lowerY2, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  exact ⟨x, y, hx_lower, hx_upper, hy_lower, hy_upper, by linarith, by linarith,
    by linarith, by linarith⟩
end Besicovitch
