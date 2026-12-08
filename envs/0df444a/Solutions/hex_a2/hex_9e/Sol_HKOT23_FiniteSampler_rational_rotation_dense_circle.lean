-- Prove2me | solution 1 for HKOT23.FiniteSampler.rational_rotation_dense_circle
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T19:11:53.143212+00:00
-- url     : https://prove2.me/submissions/cf63f7c1-cc74-4bcb-8345-02dcb25b27bb

import Mathlib

set_option autoImplicit false
set_option linter.all false

theorem solution :
    let a := Real.arccos (3/5)
    Real.cos a = 3/5 ∧ Real.sin a = 4/5 ∧
      DenseRange (fun n : ℤ => n • (a : AddCircle (2*Real.pi))) := by
  intro a
  have hc : Real.cos a = 3/5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hlo : 0 ≤ a := Real.arccos_nonneg _
  have hhi : a ≤ Real.pi := Real.arccos_le_pi _
  have hs : Real.sin a = 4/5 := by
    have H := Real.sin_sq_add_cos_sq a
    rw [hc] at H
    nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hlo hhi]
  refine ⟨hc,hs,AddCircle.denseRange_zsmul_coe_iff.mpr ?_⟩
  intro hirrat
  obtain ⟨r,hr⟩ := hirrat
  have H : a = ((2*r : ℚ):ℝ)*Real.pi := by
    have h := (eq_div_iff (by positivity : 2*Real.pi ≠ 0)).mp hr
    push_cast
    linarith [h]
  have hbad := niven ⟨2*r,H⟩ ⟨3/5,by norm_num [hc]⟩
  norm_num [hc] at hbad
