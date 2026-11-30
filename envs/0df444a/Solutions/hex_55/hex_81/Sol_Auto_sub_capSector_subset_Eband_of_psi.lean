-- Prove2me | solution 1 for Auto.sub_capSector_subset_Eband_of_psi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:56:48.416873+00:00
-- url     : https://prove2.me/submissions/e9416a7d-859d-448a-a545-66838cd89251

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_10.hex_30.Thm_Auto_sub_capSector_subset_Eband

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate
namespace Auto
theorem _root_.solution {M : ℕ} {w : ℝ} (hw : 0 < w) {c : Fin M → ℝ}
    (hc : ∀ i j : Fin M, c j - c i = 11 * w * (((j : ℤ) - (i : ℤ) : ℤ) : ℝ))
    {s : ℕ} {i j : Fin M}
    (hpsi : psi (((2:ℝ)⁻¹) ^ s * (((j : ℤ) - (i : ℤ) : ℤ) : ℝ)) ≠ 0) :
    capSector w (capInterval w (c i)) - capSector w (capInterval w (c j))
      ⊆ Eband (11 * w) s := by
  set m : ℤ := (j : ℤ) - (i : ℤ) with hm
  obtain ⟨h1, h2⟩ := support_psi_subset hpsi
  have hpow : (0:ℝ) < (2:ℝ) ^ s := by positivity
  rw [inv_pow] at h1 h2
  have hA : (2:ℝ) ^ s / 2 ≤ (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left h1 hpow.le
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpow), one_mul] at h
    linarith
  have hB : (m : ℝ) ≤ 2 * 2 ^ s := by
    have h := mul_le_mul_of_nonneg_left h2 hpow.le
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpow), one_mul] at h
    linarith
  have hone : (1:ℝ) ≤ (m : ℝ) := by
    have hp1 : (1:ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
    have hz : (0:ℤ) < m := by
      have : (0:ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    exact_mod_cast hz
  refine sub_capSector_subset_Eband hw (d := 11 * w * (m : ℝ)) (by nlinarith) ?_ ?_ ?_
  · nlinarith
  · nlinarith
  · have hji := hc i j
    have hval : c i - c j = -(11 * w * (m : ℝ)) := by
      rw [← hm] at hji
      linarith
    rw [hval, abs_neg, abs_of_nonneg (by nlinarith)]
end Auto
