-- Prove2me | solution 1 for Auto.abs_Qform_le_of_same_cap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:20:50.682039+00:00
-- url     : https://prove2.me/submissions/4febd9ad-4d9a-4f4b-9f2d-13f323b3a7ee

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_c0.hex_36.Thm_Auto_Qform_Phi_sub

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
namespace Auto
theorem _root_.solution {w r t u r' t' u' : ℝ} (_hw : 0 < w)
    (hr : 1 ≤ r) (hr2 : r ≤ 2) (hr' : 1 ≤ r') (hr'2 : r' ≤ 2)
    (hu : |u| ≤ w ^ 2) (hu' : |u'| ≤ w ^ 2) (htt : |t - t'| ≤ w) :
    |Qform (Phi r t u - Phi r' t' u')| ≤ 6 * w ^ 2 := by
  rw [Qform_Phi_sub]
  obtain ⟨hua, hub⟩ := abs_le.mp hu
  obtain ⟨hu'a, hu'b⟩ := abs_le.mp hu'
  obtain ⟨htta, httb⟩ := abs_le.mp htt
  have hsq : (t - t') ^ 2 ≤ w ^ 2 := by nlinarith
  have hsqnn : (0:ℝ) ≤ (t - t') ^ 2 := sq_nonneg _
  have hrr : 1 ≤ r * r' := by nlinarith
  have hrr4 : r * r' ≤ 4 := by nlinarith
  have hAnn : (0:ℝ) ≤ r * r' * (t - t') ^ 2 := by positivity
  have hA : r * r' * (t - t') ^ 2 ≤ 4 * w ^ 2 := by nlinarith [hsq, hsqnn, hrr4]
  have hB : |(r - r') * (u - u')| ≤ 2 * w ^ 2 := by
    rw [abs_mul]
    have h1 : |r - r'| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : |u - u'| ≤ 2 * w ^ 2 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (r - r'), abs_nonneg (u - u'), h1, h2]
  obtain ⟨hBa, hBb⟩ := abs_le.mp hB
  rw [abs_le]
  constructor <;> linarith
end Auto
