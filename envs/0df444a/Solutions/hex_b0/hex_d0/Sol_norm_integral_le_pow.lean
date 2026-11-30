-- Prove2me | solution 1 for norm_integral_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:46:17.318133+00:00
-- url     : https://prove2.me/submissions/99b1f038-0c47-4cf7-941c-7555cbd7224d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
theorem _root_.solution {f : ℝ → 𝔸} {K : ℝ} {n : ℕ}
    (hb : ∀ s, ‖f s‖ ≤ K * |s| ^ n) (t : ℝ) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ K * |t| ^ (n + 1) / (n + 1) := by
  rcases le_total 0 t with ht | ht
  · have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := f)
      (g := fun s => K * s ^ n) ht
      (Eventually.of_forall fun s hs => by
        have := hb s
        rwa [abs_of_pos hs.1] at this)
      ((continuous_const.mul (continuous_pow n)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, integral_pow] at h
    rw [abs_of_nonneg ht]
    calc _ ≤ _ := h
      _ = K * t ^ (n + 1) / (n + 1) := by
        rw [zero_pow (Nat.succ_ne_zero n), sub_zero]; ring
  · rw [intervalIntegral.integral_symm, norm_neg]
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := f)
      (g := fun s => K * (-s) ^ n) ht
      (Eventually.of_forall fun s hs => by
        have := hb s
        rwa [abs_of_nonpos hs.2] at this)
      ((continuous_const.mul ((continuous_neg).pow n)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_neg (fun s => s ^ n), integral_pow] at h
    rw [abs_of_nonpos ht]
    calc _ ≤ _ := h
      _ = K * (-t) ^ (n + 1) / (n + 1) := by
        rw [neg_zero, zero_pow (Nat.succ_ne_zero n), sub_zero]; ring
