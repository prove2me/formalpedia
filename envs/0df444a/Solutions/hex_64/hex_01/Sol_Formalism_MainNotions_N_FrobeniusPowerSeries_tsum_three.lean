-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.tsum_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:53:23.825518+00:00
-- url     : https://prove2.me/submissions/2362e449-6166-4d39-8ac6-87cd586e8c45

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
end Formalism.MainNotions.N.FrobeniusPowerSeries
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (f : ℕ → ℝ) (x₀ x₁ X : ℝ) (hf : ∀ a, 0 ≤ f a)
    (h0 : f 0 ≤ x₀) (h1 : f 1 ≤ x₁) (h2 : ∀ a, 2 ≤ a → f a ≤ X) :
    ∑' a : ℕ, f a * ((l : ℝ) - 1) ^ (-(a : ℤ)) ≤
      x₀ + x₁ / ((l : ℝ) - 1) + X / (((l : ℝ) - 1) * ((l : ℝ) - 2)) := by
  have hL : (11:ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (l:ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ((l:ℝ) - 1)⁻¹ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ((l:ℝ) - 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨eLx, eLy, eLz, px, py, pz, hx1, hy1, hz1, hyx, hzx, iy⟩ := reciprocal_bounds_of_eleven_le hL hx hy hz
  have hyl : y < 1 := by linarith
  have hterm : ∀ a : ℕ, f a * ((l : ℝ) - 1) ^ (-(a : ℤ)) = f a * y ^ a := by
    intro a
    rw [zpow_neg, zpow_natCast, hy, inv_pow]
  have hpt : ∀ i : ℕ, f i * y ^ i ≤
      X * y ^ i + ((if i = 0 then x₀ - X else 0) + (if i = 1 then (x₁ - X) * y else 0)) := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      simp
      linarith
    · by_cases hi1 : i = 1
      · subst hi1
        simp
        nlinarith [mul_le_mul_of_nonneg_right h1 py.le]
      · rw [if_neg hi0, if_neg hi1, add_zero, add_zero]
        exact mul_le_mul_of_nonneg_right (h2 i (by omega)) (pow_nonneg py.le i)
  have H := ((hasSum_geometric_of_lt_one py.le hyl).mul_left X).add
    ((hasSum_ite_eq (0:ℕ) (x₀ - X)).add (hasSum_ite_eq (1:ℕ) ((x₁ - X) * y)))
  have hfs : Summable (fun i : ℕ => f i * y ^ i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hf i) (pow_nonneg py.le i)) hpt H.summable
  have hzy : z - y = y * z := by linear_combination (-z) * eLy + y * eLz
  have e1 : (1 - y)⁻¹ = 1 + z := inv_eq_of_mul_eq_one_right (by linear_combination hzy)
  have c1 : x₁ / ((l : ℝ) - 1) = x₁ * y := by rw [hy, div_eq_mul_inv]
  have c2 : X / (((l : ℝ) - 1) * ((l : ℝ) - 2)) = X * (y * z) := by
    rw [hy, hz, div_eq_mul_inv, mul_inv]
  calc ∑' a : ℕ, f a * ((l : ℝ) - 1) ^ (-(a : ℤ)) = ∑' a : ℕ, f a * y ^ a := tsum_congr hterm
    _ ≤ X * (1 - y)⁻¹ + ((x₀ - X) + (x₁ - X) * y) := hasSum_le hpt hfs.hasSum H
    _ = x₀ + x₁ / ((l : ℝ) - 1) + X / (((l : ℝ) - 1) * ((l : ℝ) - 2)) := by
      rw [e1, c1, c2]
      linear_combination X * hzy
end Formalism.MainNotions.N.FrobeniusPowerSeries
