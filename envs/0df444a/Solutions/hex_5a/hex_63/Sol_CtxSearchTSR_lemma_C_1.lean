-- Prove2me | solution 1 for CtxSearchTSR.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:29:22.986857+00:00
-- url     : https://prove2.me/submissions/46bfef64-490c-49f9-903c-0c4e71b56ddc

import Mathlib
import Definitions.hex_9f.hex_92.Def_CtxSearchTSR_Algorithm2
import Definitions.hex_1c.hex_66.Def_CtxSearchTSR_Potentials
open Matrix

open CtxSearchTSR

namespace CtxSearchTSRAux

theorem core (m z r y1 ym : ℝ) (hr : 0 < r)
    (H : (y1 = 1 ∧ ym = 1 ∧ r / 2 ≤ z - m) ∨ (y1 = -1 ∧ ym = 1 ∧ z - m < r / 2 ∧ -(r / 2) ≤ z - m) ∨
      (y1 = -1 ∧ ym = -1 ∧ z - m < -(r / 2))) :
    (1 / 6) * ((|z - (m + r / 2 * 1)| + |z - (m + r / 2 * (-1))|) / 2) ≤
        phi m r z - (phi (m + r * y1 / (3 - 1 * y1)) (3 * r / (3 - 1 * y1)) z +
          phi (m + r * ym / (3 - (-1) * ym)) (3 * r / (3 - (-1) * ym)) z) / 2 ∧
      (1 / 6) * ((|z - (m + r / 2 * 1)| + |z - (m + r / 2 * (-1))|) / 2) =
        (1 / 6) * max |z - m| (r / 2) ∧
      (phi (m + r * y1 / (3 - 1 * y1)) (3 * r / (3 - 1 * y1)) z +
          phi (m + r * ym / (3 - (-1) * ym)) (3 * r / (3 - (-1) * ym)) z) / 2 ≤
        phi m r z - r / 12 := by
  have e5 : phi m r z = r + (m - z) ^ 2 / r := rfl
  have hrne : r ≠ 0 := hr.ne'
  rcases H with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h, h'⟩ | ⟨rfl, rfl, h⟩
  · have e1 : |z - (m + r / 2 * 1)| = z - m - r / 2 := by
      rw [abs_of_nonneg (by linarith)]; ring
    have e2 : |z - (m + r / 2 * (-1))| = z - m + r / 2 := by
      rw [abs_of_nonneg (by linarith)]; ring
    have e3 : max |z - m| (r / 2) = z - m := by
      rw [abs_of_nonneg (by linarith)]; exact max_eq_left h
    have e4 : (phi (m + r * 1 / (3 - 1 * 1)) (3 * r / (3 - 1 * 1)) z +
        phi (m + r * 1 / (3 - (-1) * 1)) (3 * r / (3 - (-1) * 1)) z) / 2 =
        5 * r / 4 + (m - z) ^ 2 / r - 2 * (z - m) / 3 := by
      unfold phi
      norm_num
      field_simp
      ring
    rw [e1, e2, e3, e4, e5]
    exact ⟨by linarith, by ring, by linarith⟩
  · have e1 : |z - (m + r / 2 * 1)| = -(z - m - r / 2) := by
      rw [abs_of_neg (by linarith)]; ring
    have e2 : |z - (m + r / 2 * (-1))| = z - m + r / 2 := by
      rw [abs_of_nonneg (by linarith)]; ring
    have e3 : max |z - m| (r / 2) = r / 2 :=
      max_eq_right (abs_le.mpr ⟨h', h.le⟩)
    have e4 : (phi (m + r * (-1) / (3 - 1 * (-1))) (3 * r / (3 - 1 * (-1))) z +
        phi (m + r * 1 / (3 - (-1) * 1)) (3 * r / (3 - (-1) * 1)) z) / 2 =
        5 * r / 6 + 4 / 3 * ((m - z) ^ 2 / r) := by
      unfold phi
      norm_num
      field_simp
      ring
    have hD : (m - z) ^ 2 / r ≤ r / 4 := by
      rw [div_le_iff₀ hr]
      nlinarith
    rw [e1, e2, e3, e4, e5]
    exact ⟨by linarith, by ring, by linarith⟩
  · have e1 : |z - (m + r / 2 * 1)| = -(z - m - r / 2) := by
      rw [abs_of_neg (by linarith)]; ring
    have e2 : |z - (m + r / 2 * (-1))| = -(z - m + r / 2) := by
      rw [abs_of_neg (by linarith)]; ring
    have e3 : max |z - m| (r / 2) = -(z - m) := by
      rw [abs_of_neg (by linarith)]; exact max_eq_left (by linarith)
    have e4 : (phi (m + r * (-1) / (3 - 1 * (-1))) (3 * r / (3 - 1 * (-1))) z +
        phi (m + r * (-1) / (3 - (-1) * (-1))) (3 * r / (3 - (-1) * (-1))) z) / 2 =
        5 * r / 4 + (m - z) ^ 2 / r + 2 * (z - m) / 3 := by
      unfold phi
      norm_num
      field_simp
      ring
    rw [e1, e2, e3, e4, e5]
    exact ⟨by linarith, by ring, by linarith⟩

theorem sgn_cases (m z r : ℝ) (hr : 0 < r) :
    (sgn0 (z - (m + r / 2 * 1)) = 1 ∧ sgn0 (z - (m + r / 2 * (-1))) = 1 ∧ r / 2 ≤ z - m) ∨
      (sgn0 (z - (m + r / 2 * 1)) = -1 ∧ sgn0 (z - (m + r / 2 * (-1))) = 1 ∧
        z - m < r / 2 ∧ -(r / 2) ≤ z - m) ∨
      (sgn0 (z - (m + r / 2 * 1)) = -1 ∧ sgn0 (z - (m + r / 2 * (-1))) = -1 ∧
        z - m < -(r / 2)) := by
  unfold sgn0
  by_cases h1 : r / 2 ≤ z - m
  · by_cases h2 : -(r / 2) ≤ z - m
    · left
      exact ⟨if_pos (by linarith), if_pos (by linarith), h1⟩
    · exfalso
      linarith
  · by_cases h2 : -(r / 2) ≤ z - m
    · right; left
      exact ⟨if_neg (by linarith), if_pos (by linarith), by linarith, h2⟩
    · right; right
      exact ⟨if_neg (by linarith), if_neg (by linarith), by linarith⟩

end CtxSearchTSRAux

theorem solution (m z r : ℝ) (hr : 0 < r) :
    let P : ℝ → ℝ := fun e => m + r / 2 * e
    let Y : ℝ → ℝ := fun e => sgn0 (z - P e)
    let mp : ℝ → ℝ := fun e => m + r * Y e / (3 - e * Y e)
    let rp : ℝ → ℝ := fun e => 3 * r / (3 - e * Y e)
    let E : (ℝ → ℝ) → ℝ := fun f => (f 1 + f (-1)) / 2
    (1 / 6) * E (fun e => |z - P e|) ≤ phi m r z - E (fun e => phi (mp e) (rp e) z) ∧
      (1 / 6) * E (fun e => |z - P e|) = (1 / 6) * max |z - m| (r / 2) ∧
      E (fun e => phi (mp e) (rp e) z) ≤ phi m r z - r / 12 := by
  intro P Y mp rp E
  exact CtxSearchTSRAux.core m z r _ _ hr (CtxSearchTSRAux.sgn_cases m z r hr)
