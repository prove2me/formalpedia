-- Prove2me | solution 1 for duhamel_inner_estimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:22:45.556924+00:00
-- url     : https://prove2.me/submissions/27bb3034-d0a4-494b-9867-462e36150dc1

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {G G' : ℝ → H} {b : ℝ} (hb : 0 ≤ b) (hG : ContinuousOn G (Icc 0 b))
    (hG' : ContinuousOn G' (Icc 0 b)) (hd : ∀ t ∈ Ioo 0 b, HasDerivAt G (G' t) t) :
    ‖G b - G 0‖ ≤ ∫ t in (0 : ℝ)..b, ‖G' t‖ ∧
      |(⟪G 0, G b⟫_ℂ).im - (∫ t in (0 : ℝ)..b, ⟪G t, G' t⟫_ℂ).im| ≤
        (∫ t in (0 : ℝ)..b, ‖G' t‖) ^ 2 := by
  have hint' : IntervalIntegrable G' volume 0 b := hG'.intervalIntegrable_of_Icc hb
  have hnint : IntervalIntegrable (fun t => ‖G' t‖) volume 0 b :=
    hG'.norm.intervalIntegrable_of_Icc hb
  set Λ := ∫ t in (0 : ℝ)..b, ‖G' t‖ with hΛ
  have hftc : ∀ s ∈ Icc 0 b, G s - G 0 = ∫ t in (0 : ℝ)..s, G' t := by
    intro s hs
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hG.mono (Icc_subset_Icc_right hs.2)) (fun t ht => hd t ⟨ht.1, ht.2.trans_le hs.2⟩)
      ((hG'.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)]
  have hbound : ∀ s ∈ Icc 0 b, ‖G s - G 0‖ ≤ Λ := by
    intro s hs
    rw [hftc s hs]
    calc ‖∫ t in (0 : ℝ)..s, G' t‖ ≤ ∫ t in (0 : ℝ)..s, ‖G' t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ Λ := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
          (Filter.Eventually.of_forall fun t => norm_nonneg _) hnint
  refine ⟨hbound b ⟨hb, le_rfl⟩, ?_⟩
  have hΛ0 : 0 ≤ Λ := intervalIntegral.integral_nonneg hb fun t _ => norm_nonneg _
  have h1 : ⟪G 0, G b⟫_ℂ = ⟪G 0, G 0⟫_ℂ + ∫ t in (0 : ℝ)..b, ⟪G 0, G' t⟫_ℂ := by
    have := (innerSL ℂ (G 0)).intervalIntegral_comp_comm hint'
    simp only [innerSL_apply_apply] at this
    rw [this, ← inner_add_right, ← hftc b ⟨hb, le_rfl⟩, add_sub_cancel]
  have h2 : (⟪G 0, G 0⟫_ℂ).im = 0 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hc1 : ContinuousOn (fun t => ⟪G t, G' t⟫_ℂ) (Icc 0 b) := hG.inner hG'
  have hc2 : ContinuousOn (fun t => ⟪G 0, G' t⟫_ℂ) (Icc 0 b) := continuousOn_const.inner hG'
  have h3 : (∫ t in (0 : ℝ)..b, ⟪G t, G' t⟫_ℂ) - ∫ t in (0 : ℝ)..b, ⟪G 0, G' t⟫_ℂ =
      ∫ t in (0 : ℝ)..b, ⟪G t - G 0, G' t⟫_ℂ := by
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hb)
      (hc2.intervalIntegrable_of_Icc hb)]
    congr 1
    funext t
    rw [inner_sub_left]
  have h4 : ‖∫ t in (0 : ℝ)..b, ⟪G t - G 0, G' t⟫_ℂ‖ ≤ Λ * Λ := by
    calc ‖∫ t in (0 : ℝ)..b, ⟪G t - G 0, G' t⟫_ℂ‖ ≤ ∫ t in (0 : ℝ)..b, Λ * ‖G' t‖ := by
          refine intervalIntegral.norm_integral_le_of_norm_le hb
            (Filter.Eventually.of_forall fun t ht => ?_) (hnint.const_mul Λ)
          calc ‖⟪G t - G 0, G' t⟫_ℂ‖ ≤ ‖G t - G 0‖ * ‖G' t‖ := norm_inner_le_norm _ _
            _ ≤ Λ * ‖G' t‖ := by
                gcongr
                exact hbound t ⟨ht.1.le, ht.2⟩
      _ = Λ * Λ := by rw [intervalIntegral.integral_const_mul]
  have h5 : (⟪G 0, G b⟫_ℂ).im - (∫ t in (0 : ℝ)..b, ⟪G t, G' t⟫_ℂ).im =
      -(∫ t in (0 : ℝ)..b, ⟪G t - G 0, G' t⟫_ℂ).im := by
    rw [h1, Complex.add_im, h2, ← h3, Complex.sub_im]
    ring
  rw [h5, abs_neg, sq]
  exact (Complex.abs_im_le_norm _).trans h4
