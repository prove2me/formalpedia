-- Prove2me | solution 1 for GlobalTheory.RealFockPos.scalar_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T12:59:37.540324+00:00
-- url     : https://prove2.me/submissions/9b796d7e-efb0-4eb7-91c8-ccb0e611cf73

import Mathlib
set_option autoImplicit false
noncomputable section
theorem solution (G H : ℂ) (hG : G ≠ 0) (hH : H ≠ 0) (e₁ e₂ : ℤ) (nS nT : ℕ) :
    (G ^ (-e₂ - (nT : ℤ)))⁻¹ * H ^ (e₁ - (nS : ℤ)) * (H ^ nS * G⁻¹ ^ nT) = G ^ e₂ * H ^ e₁ := by
  have h1 : (G ^ (-e₂ - (nT : ℤ)))⁻¹ = G ^ e₂ * G ^ nT := by
    rw [← zpow_neg, neg_sub, sub_neg_eq_add, zpow_add₀ hG, zpow_natCast, mul_comm]
  have h2 : H ^ (e₁ - (nS : ℤ)) * H ^ nS = H ^ e₁ := by
    rw [← zpow_natCast, ← zpow_add₀ hH]; simp
  have h3 : (G ^ nT) * G⁻¹ ^ nT = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hG, one_pow]
  calc _ = (G ^ e₂) * (H ^ (e₁ - (nS : ℤ)) * H ^ nS) * ((G ^ nT) * G⁻¹ ^ nT) := by rw [h1]; ring
    _ = _ := by rw [h2, h3]; ring
