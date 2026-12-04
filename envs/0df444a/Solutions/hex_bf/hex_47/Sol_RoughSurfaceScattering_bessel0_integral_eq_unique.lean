-- Prove2me | solution 1 for RoughSurfaceScattering.bessel0_integral_eq_unique
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T07:57:59.46448+00:00
-- url     : https://prove2.me/submissions/89976442-cbfd-4041-8678-d695b3059e49

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

theorem solution (k R : ℝ) (hR : 0 < R) (f : ℝ → ℂ)
    (hc : ContinuousOn f (Icc 0 R))
    (hd : ∀ s ∈ Ioo 0 R, ∃ d : ℂ, HasDerivAt f d s ∧
      (s : ℂ) * d = -((k : ℂ) ^ 2) * ∫ t in (0 : ℝ)..s, (t : ℂ) * f t)
    (h0 : f 0 = 0) : ∀ s ∈ Icc 0 R, f s = 0 := by
  -- globally continuous extension
  set fe : ℝ → ℂ := fun t => f (max 0 (min R t)) with hfe
  have hmem : ∀ t, max 0 (min R t) ∈ Icc 0 R := fun t =>
    ⟨le_max_left _ _, max_le hR.le (min_le_left _ _)⟩
  have fe_cont : Continuous fe :=
    hc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  have fe_eq : ∀ t ∈ Icc 0 R, fe t = f t := fun t ht => by
    simp only [hfe, min_eq_right ht.2, max_eq_right ht.1]
  have hde : ∀ s ∈ Ioo 0 R, HasDerivAt fe (deriv fe s) s ∧
      (s : ℂ) * deriv fe s = -((k : ℂ) ^ 2) * ∫ t in (0 : ℝ)..s, (t : ℂ) * fe t := by
    intro s hs
    obtain ⟨d, h1, h2⟩ := hd s hs
    have hev : fe =ᶠ[𝓝 s] f := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using fe_eq t (Ioo_subset_Icc_self ht)
    have h1' : HasDerivAt fe d s := h1.congr_of_eventuallyEq hev
    rw [h1'.deriv]
    refine ⟨h1', ?_⟩
    rw [h2]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hs.1.le] at ht
    simp only [fe_eq t ⟨ht.1, ht.2.trans hs.2.le⟩]
  have fe0 : fe 0 = 0 := by rw [fe_eq 0 ⟨le_rfl, hR.le⟩, h0]
  set F : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, ‖fe t‖ with hF
  have hnc : Continuous fun t => ‖fe t‖ := fe_cont.norm
  have F_der : ∀ x, HasDerivAt F ‖fe x‖ x := fun x =>
    (hnc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have F_nn : ∀ s, 0 ≤ s → 0 ≤ F s := fun s hs =>
    intervalIntegral.integral_nonneg hs fun t _ => norm_nonneg _
  have F_mono : ∀ t s, 0 ≤ t → t ≤ s → F t ≤ F s := fun t s ht hts =>
    intervalIntegral.integral_mono_interval le_rfl ht hts
      (Eventually.of_forall fun _ => norm_nonneg _) (hnc.intervalIntegrable _ _)
  -- derivative bound
  have dbound : ∀ s ∈ Ioc 0 R, ∀ t ∈ Ioo 0 s, ‖deriv fe t‖ ≤ k ^ 2 * F s := by
    intro s hs t ht
    have htR : t ∈ Ioo 0 R := ⟨ht.1, ht.2.trans_le hs.2⟩
    have e := (hde t htR).2
    have hint : ‖∫ τ in (0 : ℝ)..t, (τ : ℂ) * fe τ‖ ≤ t * F t := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1.le).trans ?_
      rw [hF]; dsimp only
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1.le
        ((Complex.continuous_ofReal.mul fe_cont).norm.intervalIntegrable _ _)
        ((continuous_const.mul hnc).intervalIntegrable _ _) fun τ hτ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.1]
      exact mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)
    have h1 : t * ‖deriv fe t‖ ≤ k ^ 2 * (t * F t) := by
      have := congrArg norm e
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, norm_neg,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
      rw [this]
      exact mul_le_mul_of_nonneg_left hint (sq_nonneg k)
    have h2 : ‖deriv fe t‖ ≤ k ^ 2 * F t := by
      have : t * ‖deriv fe t‖ ≤ t * (k ^ 2 * F t) := by linarith
      exact le_of_mul_le_mul_left this ht.1
    exact h2.trans (mul_le_mul_of_nonneg_left (F_mono t s ht.1.le ht.2.le) (sq_nonneg k))
  -- pointwise bound ‖fe s‖ ≤ k^2 s F s
  have pbound : ∀ s ∈ Ioc 0 R, ‖fe s‖ ≤ k ^ 2 * F s * s := by
    intro s hs
    have hC : 0 ≤ k ^ 2 * F s := mul_nonneg (sq_nonneg k) (F_nn s hs.1.le)
    have hε : ∀ ε ∈ Ioo 0 s, ‖fe s - fe ε‖ ≤ k ^ 2 * F s * s := by
      intro ε hε
      have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fe) (a := ε) (b := s)
        (f' := deriv fe) (C := k ^ 2 * F s) fe_cont.continuousOn ?_ ?_ s ⟨hε.2.le, le_rfl⟩
      · exact this.trans (mul_le_mul_of_nonneg_left (by linarith [hε.1]) hC)
      · intro x hx
        exact ((hde x ⟨hε.1.trans_le hx.1, hx.2.trans_le hs.2⟩).1).hasDerivWithinAt
      · intro x hx
        exact dbound s hs x ⟨hε.1.trans_le hx.1, hx.2⟩
    have hlim : Tendsto (fun ε => ‖fe s - fe ε‖) (𝓝[>] 0) (𝓝 ‖fe s - fe 0‖) :=
      ((continuous_const.sub fe_cont).norm.tendsto 0).mono_left nhdsWithin_le_nhds
    have := le_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsGT hs.1] with ε hε' using hε ε hε')
    rwa [fe0, sub_zero] at this
  -- Gronwall for F
  have hK : 0 ≤ k ^ 2 * R := mul_nonneg (sq_nonneg k) hR.le
  have gr := norm_le_gronwallBound_of_norm_deriv_right_le (f := F) (f' := fun x => ‖fe x‖)
    (δ := 0) (K := k ^ 2 * R) (ε := 0) (a := 0) (b := R)
    (fun x _ => (F_der x).continuousAt.continuousWithinAt)
    (fun x _ => (F_der x).hasDerivWithinAt) (by simp [hF]) (by
      intro x hx
      rw [norm_norm, add_zero, Real.norm_of_nonneg (F_nn x hx.1)]
      rcases hx.1.lt_or_eq with h | h
      · refine (pbound x ⟨h, hx.2.le⟩).trans ?_
        have h3 := F_nn x hx.1
        have h4 : k ^ 2 * F x * x ≤ k ^ 2 * F x * R :=
          mul_le_mul_of_nonneg_left hx.2.le (mul_nonneg (sq_nonneg k) h3)
        linarith [h4, show k ^ 2 * R * F x = k ^ 2 * F x * R by ring]
      · subst h; rw [fe0, norm_zero]; exact mul_nonneg hK (F_nn 0 le_rfl))
  have F0 : ∀ x ∈ Icc 0 R, F x = 0 := by
    intro x hx
    have := gr x hx
    rw [gronwallBound_ε0_δ0] at this
    exact le_antisymm ((le_abs_self _).trans (by simpa using this)) (F_nn x hx.1)
  intro s hs
  rcases hs.1.lt_or_eq with h | h
  · have := pbound s ⟨h, hs.2⟩
    rw [F0 s hs, mul_zero, zero_mul] at this
    rw [← fe_eq s hs]; exact norm_le_zero_iff.mp this
  · subst h; exact h0
