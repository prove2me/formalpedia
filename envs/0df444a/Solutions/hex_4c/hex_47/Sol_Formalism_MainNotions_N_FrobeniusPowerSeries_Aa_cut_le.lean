-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.Aa_cut_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:53:20.25803+00:00
-- url     : https://prove2.me/submissions/a0a3a7c6-c0d9-477c-8b82-a4ab5bfe2b33

import Mathlib
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Theorems.hex_af.hex_fb.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_cW_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
private theorem reciprocal_bounds_of_eleven_le {L x y z : ℝ} (hL : 11 ≤ L) (hx : x = L⁻¹) (hy : y = (L - 1)⁻¹)
    (hz : z = (L - 2)⁻¹) :
    L * x = 1 ∧ L * y = 1 + y ∧ (L - 2) * z = 1 ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    x ≤ 1 / 11 ∧ y ≤ 1 / 10 ∧ z ≤ 1 / 9 ∧ y ≤ 11 / 10 * x ∧ z ≤ 11 / 9 * x ∧
    y = x + x * y := by
  subst hx hy hz
  have h0 : (0:ℝ) < L := by linarith
  have h1 : (0:ℝ) < L - 1 := by linarith
  have h2 : (0:ℝ) < L - 2 := by linarith
  have e0 : L * L⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have e1 : (L - 1) * (L - 1)⁻¹ = 1 := mul_inv_cancel₀ h1.ne'
  have e2 : (L - 2) * (L - 2)⁻¹ = 1 := mul_inv_cancel₀ h2.ne'
  have p0 : 0 < L⁻¹ := inv_pos.mpr h0
  have p1 : 0 < (L - 1)⁻¹ := inv_pos.mpr h1
  have p2 : 0 < (L - 2)⁻¹ := inv_pos.mpr h2
  have q0 : L⁻¹ ≤ 1 / 11 := by nlinarith [mul_le_mul_of_nonneg_left hL p0.le]
  have q1 : (L - 1)⁻¹ ≤ 1 / 10 := by
    nlinarith [mul_le_mul_of_nonneg_left (show (10:ℝ) ≤ L - 1 by linarith) p1.le]
  have q2 : (L - 2)⁻¹ ≤ 1 / 9 := by
    nlinarith [mul_le_mul_of_nonneg_left (show (9:ℝ) ≤ L - 2 by linarith) p2.le]
  have iy : (L - 1)⁻¹ = L⁻¹ + L⁻¹ * (L - 1)⁻¹ := by
    linear_combination (-(L - 1)⁻¹) * e0 + L⁻¹ * e1
  have iz : (L - 2)⁻¹ = L⁻¹ + 2 * (L⁻¹ * (L - 2)⁻¹) := by
    linear_combination (-(L - 2)⁻¹) * e0 + L⁻¹ * e2
  refine ⟨e0, by linear_combination e1, e2, p0, p1, p2, q0, q1, q2, ?_, ?_, iy⟩
  · nlinarith [mul_le_mul_of_nonneg_left q1 p0.le]
  · nlinarith [mul_le_mul_of_nonneg_left q2 p0.le]
private theorem reciprocal_product_bounds_of_eleven_le {x y z : ℝ} (px : 0 < x) (py : 0 < y) (pz : 0 < z) (hx1 : x ≤ 1 / 11)
    (hy1 : y ≤ 1 / 10) (hz1 : z ≤ 1 / 9) (hyx : y ≤ 11 / 10 * x) (hzx : z ≤ 11 / 9 * x) :
    x ^ 2 ≤ x / 11 ∧ x * y ≤ 11 / 10 * x ^ 2 ∧ y + y ^ 2 ≤ 121 / 100 * x ∧ y + y ^ 2 ≤ 11 / 100 ∧
    z * (y + y ^ 2) ≤ 3 / 2 * x ^ 2 ∧ z * (y + y ^ 2) ≤ 11 / 900 ∧ y ^ 2 ≤ 121 / 100 * x ^ 2 ∧
    y ^ 2 ≤ 1 / 100 ∧ y ^ 2 * z ≤ 121 / 900 * x ^ 2 ∧ y ^ 2 * z ≤ 1 / 900 ∧
    z * y ≤ 121 / 90 * x ^ 2 ∧ z * y ≤ 1 / 90 := by
  have a1 : x ^ 2 ≤ x / 11 := by nlinarith [mul_le_mul_of_nonneg_left hx1 px.le]
  have a2 : x * y ≤ 11 / 10 * x ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hyx px.le]
  have hyy := mul_le_mul_of_nonneg_left hy1 py.le
  have a3 : y + y ^ 2 ≤ 121 / 100 * x := by nlinarith
  have a4 : y + y ^ 2 ≤ 11 / 100 := by nlinarith
  have hP0 : 0 ≤ y + y ^ 2 := add_nonneg py.le (sq_nonneg y)
  have a5 : z * (y + y ^ 2) ≤ 3 / 2 * x ^ 2 := by
    have := mul_le_mul hzx a3 hP0 (by linarith : (0:ℝ) ≤ 11 / 9 * x)
    nlinarith [sq_nonneg x]
  have a6 : z * (y + y ^ 2) ≤ 11 / 900 := by
    have := mul_le_mul hz1 a4 hP0 (by norm_num : (0:ℝ) ≤ 1 / 9)
    linarith
  have a7 : y ^ 2 ≤ 121 / 100 * x ^ 2 := by
    have := mul_le_mul hyx hyx py.le (by linarith : (0:ℝ) ≤ 11 / 10 * x)
    nlinarith
  have a8 : y ^ 2 ≤ 1 / 100 := by nlinarith
  have a9 : y ^ 2 * z ≤ 121 / 900 * x ^ 2 := by
    have := mul_le_mul a7 hz1 pz.le (by positivity : (0:ℝ) ≤ 121 / 100 * x ^ 2)
    linarith
  have a10 : y ^ 2 * z ≤ 1 / 900 := by
    have := mul_le_mul a8 hz1 pz.le (by norm_num : (0:ℝ) ≤ 1 / 100)
    linarith
  have a11 : z * y ≤ 121 / 90 * x ^ 2 := by
    have := mul_le_mul hzx hyx py.le (by linarith : (0:ℝ) ≤ 11 / 9 * x)
    nlinarith
  have a12 : z * y ≤ 1 / 90 := by
    have := mul_le_mul hz1 hy1 py.le (by norm_num : (0:ℝ) ≤ 1 / 9)
    linarith
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
private theorem logb_two_mul_natCast_nonneg_of_eleven_le (l n : ℕ) (hl : 11 ≤ l) : 0 ≤ Real.logb l (2 * (n : ℝ)) := by
  have hL : (1:ℝ) < l := by
    have : (11:ℝ) ≤ l := by exact_mod_cast hl
    linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · apply Real.logb_nonneg hL
    have : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
set_option maxHeartbeats 800000
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (h w S η H H₁ H₂ : ℕ) (hη : η + 1 ≤ h)
    (hH : H ≤ h + η) (hH₁ : H₁ ≤ h + η) (hH₂ : H₂ ≤ w + S + η) (s A : ℝ)
    (hs : s ≤ ((H₁ : ℝ) + cW l H + 3) + ((H₂ : ℝ) + cW l H + 3) / ((l : ℝ) - 1) +
      ((H : ℝ) + cW l H + 3) / (((l : ℝ) - 1) * ((l : ℝ) - 2)))
    (hA : A ≤ s / ((l : ℝ) - 1) + 1) :
    A ≤ (H₁ : ℝ) / l + 2 * Sg l h w S η := by
  have hL : (11:ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (l:ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ((l:ℝ) - 1)⁻¹ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ((l:ℝ) - 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨eLx, eLy, eLz, px, py, pz, hx1, hy1, hz1, hyx, hzx, iy⟩ := reciprocal_bounds_of_eleven_le hL hx hy hz
  obtain ⟨hx2, hxy, -, -, -, -, hy2, hy2', hy2z, hy2z', -⟩ :=
    reciprocal_product_bounds_of_eleven_le px py pz hx1 hy1 hz1 hyx hzx
  have cw1 : ((w:ℝ) + S + η) / l = ((w:ℝ) + S + η) * x := by rw [hx, div_eq_mul_inv]
  have ch1 : (h:ℝ) / (l:ℝ) ^ 2 = (h:ℝ) * x ^ 2 := by rw [hx, inv_pow, div_eq_mul_inv]
  have n1 : 0 ≤ (w:ℝ) * x := mul_nonneg (Nat.cast_nonneg _) px.le
  have n2 : 0 ≤ (S:ℝ) * x := mul_nonneg (Nat.cast_nonneg _) px.le
  have n3 : 0 ≤ (η:ℝ) * x := mul_nonneg (Nat.cast_nonneg _) px.le
  have n4 : 0 ≤ (h:ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg x)
  have hc := cW_le l hl h η H hη hH
  have hg := logb_two_mul_natCast_nonneg_of_eleven_le l h hl
  have c1 : (H₁:ℝ) / l = (H₁:ℝ) * x := by rw [hx, div_eq_mul_inv]
  have hH1r : (H₁:ℝ) ≤ (h:ℝ) + η := by exact_mod_cast hH₁
  have hHr : (H:ℝ) ≤ (h:ℝ) + η := by exact_mod_cast hH
  have hhη : (0:ℝ) ≤ (h:ℝ) + η := by positivity
  have hu0 : (0:ℝ) ≤ (w:ℝ) + S + η := by positivity
  have hc3 : (0:ℝ) ≤ (cW l H : ℝ) + 3 := by positivity
  have d0 : (H₁:ℝ) * y = (H₁:ℝ) * x + (H₁:ℝ) * (x * y) := by linear_combination (H₁:ℝ) * iy
  have d1 := mul_le_mul hH1r hxy (mul_nonneg px.le py.le) hhη
  have d2 := mul_le_mul_of_nonneg_left hy1 hc3
  have d7 := mul_le_mul_of_nonneg_left hx2 (Nat.cast_nonneg η : (0:ℝ) ≤ η)
  have d8 := mul_le_mul_of_nonneg_left hx2 hu0
  have e3 : s / ((l : ℝ) - 1) = s * y := by rw [hy, div_eq_mul_inv]
  rw [e3] at hA
  have e1 : ((H₂ : ℝ) + cW l H + 3) / ((l : ℝ) - 1) = ((H₂ : ℝ) + cW l H + 3) * y := by
    rw [hy, div_eq_mul_inv]
  have e2 : ((H : ℝ) + cW l H + 3) / (((l : ℝ) - 1) * ((l : ℝ) - 2)) =
      ((H : ℝ) + cW l H + 3) * (y * z) := by
    rw [hy, hz, div_eq_mul_inv, mul_inv]
  rw [e1, e2] at hs
  have hsy := mul_le_mul_of_nonneg_right hs py.le
  have hH2r : (H₂:ℝ) ≤ (w:ℝ) + S + η := by exact_mod_cast hH₂
  have d3 := mul_le_mul hH2r hy2 (sq_nonneg y) hu0
  have d4 := mul_le_mul_of_nonneg_left hy2' hc3
  have d5 := mul_le_mul hHr hy2z (mul_nonneg (sq_nonneg y) pz.le) hhη
  have d6 := mul_le_mul_of_nonneg_left hy2z' hc3
  unfold Sg
  linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries
