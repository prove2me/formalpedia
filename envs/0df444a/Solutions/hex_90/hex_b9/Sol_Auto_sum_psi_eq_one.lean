-- Prove2me | solution 1 for Auto.sum_psi_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:56:31.716147+00:00
-- url     : https://prove2.me/submissions/ca096bad-6a7e-45f5-9511-30c5a953fd2d

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_8e.hex_e8.Thm_Auto_psi_eq_sub
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self



set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
namespace Auto
theorem _root_.solution {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hkn : (k : ℝ) ≤ 2 ^ n) :
    ∑ s ∈ Finset.range (n + 1), psi (((2:ℝ)⁻¹) ^ s * k) = 1 := by
  set G : ℕ → ℝ := fun s ↦ eta (((2:ℝ)⁻¹) ^ s * (2 * k)) with hG
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hterm : ∀ s : ℕ, psi (((2:ℝ)⁻¹) ^ s * k) = G (s + 1) - G s := by
    intro s
    have hxpos : (0:ℝ) < ((2:ℝ)⁻¹) ^ s * k := by positivity
    rw [psi_eq_sub hxpos, hG]
    congr 2
    · rw [pow_succ]
      ring
    · ring
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_range_sub G]
  have hk1 : (1:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hG0 : G 0 = 0 := by
    rw [hG]
    simp only [pow_zero, one_mul]
    exact eta_eq_zero (by nlinarith)
  have hGn : G (n + 1) = 1 := by
    rw [hG]
    have hpown : (0:ℝ) < 2 ^ n := by positivity
    have heq : ((2:ℝ)⁻¹) ^ (n + 1) * (2 * k) = (k : ℝ) / 2 ^ n := by
      rw [inv_pow, pow_succ]
      field_simp
    have hle : ((2:ℝ)⁻¹) ^ (n + 1) * (2 * k) ≤ 1 := by
      rw [heq, div_le_one hpown]
      exact hkn
    have hvpos : (0:ℝ) < ((2:ℝ)⁻¹) ^ (n + 1) * (2 * k) := by positivity
    exact eta_eq_one (by nlinarith [hle, hvpos])
  rw [hG0, hGn, sub_zero]
end Auto
