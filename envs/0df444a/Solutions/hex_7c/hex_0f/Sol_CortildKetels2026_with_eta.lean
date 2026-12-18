-- Prove2me | solution 1 for CortildKetels2026.with_eta
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:17:38.007483+00:00
-- url     : https://prove2.me/submissions/81302851-f87a-4634-ac49-97b587139bb2

import Theorems.hex_56.hex_02.Thm_CortildKetels2026_lem_two_point

open CortildKetels2026
open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L μ η : ℝ) (hf : LSmooth L f) (hPL : PLIneq μ f)
    (hμ : 0 < μ) (hμL : μ < L) (hη : 0 < η) (hηL : η ≤ 1 / L) (x : E) :
    f (x - η • ∇ f x) - (⨅ y, f y) ≤ (1 - η * μ) * (f x - (⨅ y, f y) - η / 2 * ‖∇ f x‖ ^ 2) := by
  have hL := hμ.trans hμL
  have hle : L ≤ 1 / η := by
    rw [le_div_iff₀ hη, mul_comm]
    exact (le_div_iff₀ hL).mp hηL
  have hf' : LSmooth (1 / η) f := ⟨hf.1, fun a b =>
    (hf.2 a b).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩
  have hlt := hμL.trans_le hle
  let y := x - η • ∇ f x
  have hz : y - x + (1 / (1 / η)) • ∇ f x = 0 := by
    rw [one_div_one_div]
    unfold y
    abel
  have h := (lem_two_point f (1 / η) μ hf' hPL.1 hμ hlt).mp hPL x y
  have hs : 0 ≤ 2 * μ * (f y - ⨅ z, f z) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (ciInf_le hPL.1 y))
  rw [hz, norm_zero, mul_zero, sub_zero, max_eq_left (Real.sqrt_nonneg _),
    Real.sq_sqrt hs, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
  have hc : 0 < 1 - η * μ := by
    rw [sub_pos, mul_comm]
    exact (lt_div_iff₀ hη).mp hlt
  rw [show 2 * μ * (f y - ⨅ z, f z) / (2 * (1 / η - μ)) =
      η * μ * (f y - ⨅ z, f z) / (1 - η * μ) by
        have hn := (sub_pos.mpr hlt).ne'
        field_simp,
    show -‖∇ f x‖ ^ 2 / (2 * (1 / η)) = -(η / 2 * ‖∇ f x‖ ^ 2) by field_simp] at h
  have h' := (div_le_iff₀ hc).mp (le_sub_left_of_add_le h)
  change f y - (⨅ z, f z) ≤ _
  linarith only [h']
