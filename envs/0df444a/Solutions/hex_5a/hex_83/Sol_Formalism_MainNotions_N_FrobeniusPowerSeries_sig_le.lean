-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.sig_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:24:11.708349+00:00
-- url     : https://prove2.me/submissions/38ecc8de-ccf3-43d7-a00b-9d7f8e6fa105

import Mathlib
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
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
private theorem mul_div_sub_one_sq_eq_mul_add_sq (v L y : ℝ) (hy : y = (L - 1)⁻¹) (eLy : L * y = 1 + y) :
    v * L / (L - 1) ^ 2 = v * (y + y ^ 2) := by
  have key : L * y ^ 2 = y + y ^ 2 := by linear_combination y * eLy
  rw [← key, hy, inv_pow]
  ring
end Formalism.MainNotions.N.FrobeniusPowerSeries
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (h w S η : ℕ) (h1 : 1 ≤ h) (hG : w + S ≤ h) :
    (⌈((2 * (w + S) : ℕ) + ((2 * h / (l - 1) + 1 : ℕ) : ℝ)) * l / ((l : ℝ) - 1) ^ 2 + 1⌉₊ : ℝ) ≤
      3 * Sg l h w S η := by
  have hL : (11:ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (l:ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ((l:ℝ) - 1)⁻¹ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ((l:ℝ) - 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨eLx, eLy, eLz, px, py, pz, hx1, hy1, hz1, hyx, hzx, iy⟩ := reciprocal_bounds_of_eleven_le hL hx hy hz
  have cw1 : ((w:ℝ) + S + η) / l = ((w:ℝ) + S + η) * x := by rw [hx, div_eq_mul_inv]
  have ch1 : (h:ℝ) / (l:ℝ) ^ 2 = (h:ℝ) * x ^ 2 := by rw [hx, inv_pow, div_eq_mul_inv]
  have n1 : 0 ≤ (w:ℝ) * x := mul_nonneg (Nat.cast_nonneg _) px.le
  have n2 : 0 ≤ (S:ℝ) * x := mul_nonneg (Nat.cast_nonneg _) px.le
  have n3 : 0 ≤ (η:ℝ) * x := mul_nonneg (Nat.cast_nonneg _) px.le
  have n4 : 0 ≤ (h:ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg x)
  have hx2 : x ^ 2 ≤ x / 11 := by nlinarith [mul_le_mul_of_nonneg_left hx1 px.le]
  have hg := logb_two_mul_natCast_nonneg_of_eleven_le l h hl
  have hl1 : ((l - 1 : ℕ) : ℝ) = (l:ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ l by omega), Nat.cast_one]
  have hm : ((2 * h / (l - 1) : ℕ) : ℝ) ≤ 2 * (h:ℝ) * y := by
    calc ((2 * h / (l - 1) : ℕ) : ℝ) ≤ ((2 * h : ℕ) : ℝ) / ((l - 1 : ℕ) : ℝ) := Nat.cast_div_le
      _ = 2 * (h:ℝ) * y := by
        rw [hl1, hy, div_eq_mul_inv]
        push_cast <;> ring
  have e1 : ((2 * (w + S) : ℕ) : ℝ) = 2 * ((w:ℝ) + S) := by push_cast <;> ring
  have e2 : ((2 * h / (l - 1) + 1 : ℕ) : ℝ) = ((2 * h / (l - 1) : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  refine le_trans (Nat.ceil_lt_add_one ?_).le ?_
  · positivity
  rw [mul_div_sub_one_sq_eq_mul_add_sq _ _ _ hy eLy]
  have hP0 : 0 ≤ y + y ^ 2 := add_nonneg py.le (sq_nonneg y)
  have hP1 : y + y ^ 2 ≤ 121 / 100 * x := by nlinarith [mul_le_mul_of_nonneg_left hy1 py.le]
  have hhy : 0 ≤ (h:ℝ) * y := mul_nonneg (Nat.cast_nonneg _) py.le
  have hV : ((2 * (w + S) : ℕ) : ℝ) + ((2 * h / (l - 1) + 1 : ℕ) : ℝ) ≤
      2 * ((w:ℝ) + S) + 2 * (h:ℝ) * y + 1 := by
    rw [e1, e2]
    linarith
  have hV0 : (0:ℝ) ≤ 2 * ((w:ℝ) + S) + 2 * (h:ℝ) * y + 1 := by
    have hw0 : (0:ℝ) ≤ w := Nat.cast_nonneg _
    have hS0 : (0:ℝ) ≤ S := Nat.cast_nonneg _
    linarith
  have b1 := mul_le_mul hV hP1 hP0 hV0
  have hxy : x * y ≤ 11 / 10 * x ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hyx px.le]
  have b2 := mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg h : (0:ℝ) ≤ h)
  unfold Sg
  linarith
end Formalism.MainNotions.N.FrobeniusPowerSeries
