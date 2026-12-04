-- Prove2me | solution 1 for FiniteEnergyPlane.exists_isCompact_mapsTo_strip_of_gradNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T13:21:30.454892+00:00
-- url     : https://prove2.me/submissions/bc85c917-7604-46bd-b376-aede6e53e335

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.hex_27.hex_c9.Thm_FiniteEnergyPlane_isCompact_energySurface
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.RealDeriv



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem bpco_img_decomp {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : H (proj H y) = 1 ∧ y = Real.exp (2 * aCoord H y) • proj H y := by
  obtain ⟨r, ⟨hr0, hr1⟩, -⟩ := hH.2.1 y hy
  have e1 : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := ⟨r, hr0, hr1⟩
  have hs : scaleToS H y = Classical.choose e1 := by unfold scaleToS; rw [dif_pos e1]
  obtain ⟨hs0, hs1⟩ := Classical.choose_spec e1
  refine ⟨by unfold proj; rw [hs]; exact hs1, ?_⟩
  unfold proj aCoord
  rw [hs, smul_smul]
  have : Real.exp (2 * (-Real.log (Classical.choose e1) / 2)) = (Classical.choose e1)⁻¹ := by
    rw [show 2 * (-Real.log (Classical.choose e1) / 2) = -Real.log (Classical.choose e1) by ring,
      Real.exp_neg, Real.exp_log hs0]
  rw [this, inv_mul_cancel₀ hs0.ne', one_smul]

theorem bpco_img_aCoord_of_mem {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (x : V n) (hx : H x = 1) : aCoord H x = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hx
    simp at this
  obtain ⟨r, ⟨hr0, hr1⟩, hru⟩ := hH.2.1 x hx0
  have e1 : ∃ r : ℝ, 0 < r ∧ H (r • x) = 1 := ⟨r, hr0, hr1⟩
  have h1 : scaleToS H x = 1 := by
    unfold scaleToS
    rw [dif_pos e1]
    have := hru _ (Classical.choose_spec e1)
    have h1' := hru 1 ⟨one_pos, by rw [one_smul]; exact hx⟩
    rw [this, h1']
  unfold aCoord; rw [h1, Real.log_one]; simp

theorem bpco_img {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (v : ℕ → ℂ → V n) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ 1 (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ energySurface H)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2) :
    ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q → ∃ K' : Set (V n), IsCompact K' ∧
      K' ⊆ {y | y ≠ 0} ∧ ∀ᶠ k in atTop, Set.MapsTo (v k) Q K' := by
  -- the a-coordinate bound
  have hab : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → |aCoord H (v k z)| ≤ 2 * z.im := by
    intro k z hz hzR
    set y := z.im with hy
    rcases hz.lt_or_eq with hy0 | hy0
    · -- the vertical segment from z.re to z
      let γ : ℝ → ℂ := fun t => (z.re : ℂ) + (t : ℂ) * ((y : ℂ) * Complex.I)
      have hγre : ∀ t, (γ t).re = z.re := fun t => by simp [γ]
      have hγim : ∀ t, (γ t).im = t * y := fun t => by simp [γ]
      have hγn : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ ‖z‖ := by
        intro t ht
        have h2 : ‖γ t‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
            hγre, hγim]
          have : (t * y) * (t * y) ≤ y * y := by
            have h0 : 0 ≤ t * y := mul_nonneg ht.1 hy0.le
            have h1 : t * y ≤ y := by nlinarith [ht.2]
            nlinarith
          rw [← hy]; linarith
        exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h2
      have hγD : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ < R k} := fun t ht =>
        ⟨by rw [hγim]; exact mul_nonneg ht.1 hy0.le, lt_of_le_of_lt (hγn t ht) hzR⟩
      have hγd : ∀ t, HasDerivAt γ ((y : ℂ) * Complex.I) t := by
        intro t
        have := ((hasDerivAt_id t).ofReal_comp.mul_const ((y : ℂ) * Complex.I)).const_add
          (z.re : ℂ)
        simpa [γ] using this
      let h : ℝ → ℝ := fun t => aCoord H (v k (γ t))
      -- continuity on [0, 1]
      have hcont : ContinuousOn h (Icc 0 1) := by
        intro t ht
        have hvc : ContinuousWithinAt (v k) {z : ℂ | 0 ≤ z.im ∧ ‖z‖ < R k} (γ t) :=
          (hv k).continuousOn _ (hγD t ht)
        have hac : ContinuousAt (aCoord H) (v k (γ t)) :=
          (contDiffAt_aCoord_proj H hH _ (hv₀ k _ (hγD t ht).1 (hγD t ht).2)).1.continuousAt
        have hvγ : ContinuousWithinAt (fun s => v k (γ s)) (Icc 0 1) t :=
          hvc.comp (hγd t).continuousAt.continuousWithinAt fun s hs => hγD s hs
        exact ContinuousAt.comp_continuousWithinAt (f := fun s => v k (γ s)) (x := t) hac hvγ
      -- derivative bound on (0, 1]
      have hderiv : ∀ t, 0 < t → t ≤ 1 → HasDerivAt h
          (fderiv ℝ (fun w => aCoord H (v k w)) (γ t) ((y : ℂ) * Complex.I)) t := by
        intro t ht0 ht1
        have hU : IsOpen {z : ℂ | 0 < z.im ∧ ‖z‖ < R k} :=
          (isOpen_lt continuous_const Complex.continuous_im).and
            (isOpen_lt continuous_norm continuous_const)
        have hmem : γ t ∈ {z : ℂ | 0 < z.im ∧ ‖z‖ < R k} :=
          ⟨by rw [hγim]; exact mul_pos ht0 hy0, (hγD t ⟨ht0.le, ht1⟩).2⟩
        have hvd : DifferentiableAt ℝ (v k) (γ t) :=
          ((hv k).differentiableOn (by simp) _ (hγD t ⟨ht0.le, ht1⟩)).differentiableAt
            (Filter.mem_of_superset (hU.mem_nhds hmem) fun w hw => ⟨hw.1.le, hw.2⟩)
        have had : DifferentiableAt ℝ (aCoord H) (v k (γ t)) :=
          (contDiffAt_aCoord_proj H hH _ (hv₀ k _ (hγD t ⟨ht0.le, ht1⟩).1
            (hγD t ⟨ht0.le, ht1⟩).2)).1.differentiableAt (by simp)
        have hcd : DifferentiableAt ℝ (fun w => aCoord H (v k w)) (γ t) := had.comp _ hvd
        exact hcd.hasFDerivAt.comp_hasDerivAt t (hγd t)
      have hbound : ∀ t, 0 < t → t ≤ 1 →
          ‖fderiv ℝ (fun w => aCoord H (v k w)) (γ t) ((y : ℂ) * Complex.I)‖ ≤ 2 * y := by
        intro t ht0 ht1
        have hg := hgrad k (γ t) (by rw [hγim]; exact mul_pos ht0 hy0) (hγD t ⟨ht0.le, ht1⟩).2
        have hle : ‖fderiv ℝ (fun w => aCoord H (v k w)) (γ t)‖ ≤ 2 := by
          refine le_trans ?_ hg
          unfold gradNorm
          exact le_add_of_nonneg_right (norm_nonneg _)
        have hyI : ‖(y : ℂ) * Complex.I‖ = y := by
          simp [abs_of_pos hy0]
        calc _ ≤ ‖fderiv ℝ (fun w => aCoord H (v k w)) (γ t)‖ * ‖(y : ℂ) * Complex.I‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 2 * y := by
              rw [hyI]; exact mul_le_mul_of_nonneg_right hle hy0.le
      -- mean value on [ε, 1]
      have hmv : ∀ ε ∈ Ioo (0 : ℝ) 1, |h 1| ≤ |h ε| + 2 * y := by
        intro ε hε
        have := norm_image_sub_le_of_norm_deriv_le_segment' (a := ε) (b := 1) (f := h)
          (f' := fun t => fderiv ℝ (fun w => aCoord H (v k w)) (γ t) ((y : ℂ) * Complex.I))
          (C := 2 * y)
          (fun t ht => (hderiv t (lt_of_lt_of_le hε.1 ht.1) ht.2).hasDerivWithinAt)
          (fun t ht => hbound t (lt_of_lt_of_le hε.1 ht.1) ht.2.le) 1 ⟨hε.2.le, le_rfl⟩
        rw [Real.norm_eq_abs] at this
        have h3 : 2 * y * (1 - ε) ≤ 2 * y := by nlinarith [hε.1]
        have h4 := abs_sub_abs_le_abs_sub (h 1) (h ε)
        linarith
      -- let ε → 0
      have hh0 : h 0 = 0 := by
        have hγ0 : γ 0 = ((z.re : ℝ) : ℂ) := by simp [γ]
        have hmem : v k (z.re : ℂ) ∈ energySurface H :=
          hb k z.re (lt_of_le_of_lt (Complex.abs_re_le_norm z) hzR)
        simp only [h, hγ0]
        exact bpco_img_aCoord_of_mem H hH _ hmem
      have hlim : Tendsto (fun ε => |h ε| + 2 * y) (𝓝[>] 0) (𝓝 (|h 0| + 2 * y)) := by
        have hc : ContinuousWithinAt h (Ioo 0 1) 0 :=
          (hcont 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self
        rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT one_pos] at hc
        exact (hc.abs).add_const _
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |h 1| ≤ |h ε| + 2 * y := by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε using hmv ε hε
      have hfin := ge_of_tendsto hlim hev
      rw [hh0, abs_zero, zero_add] at hfin
      have hγ1 : γ 1 = z := by
        apply Complex.ext <;> simp [γ, hy]
      simpa [h, hγ1] using hfin
    · -- z is real
      have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa [hy] using hy0.symm)
      have hmem : v k (z.re : ℂ) ∈ energySurface H :=
        hb k z.re (lt_of_le_of_lt (Complex.abs_re_le_norm z) hzR)
      rw [hzr, bpco_img_aCoord_of_mem H hH _ hmem, ← hy0]
      simp
  intro Q hQ hQc
  obtain ⟨r, hr⟩ := hQc.isBounded.subset_closedBall 0
  set S := energySurface H
  have hS : IsCompact S := isCompact_energySurface H hH
  refine ⟨(fun p : ℝ × V n => Real.exp (2 * p.1) • p.2) '' (Icc (-2 * r) (2 * r) ×ˢ S),
    (isCompact_Icc.prod hS).image (by fun_prop), ?_, ?_⟩
  · rintro _ ⟨⟨a, x⟩, ⟨-, hx⟩, rfl⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      have := hH.2.2 0 hx
      simp at this
    exact smul_ne_zero (Real.exp_pos _).ne' hx0
  · filter_upwards [hR.eventually_gt_atTop r] with k hk
    intro z hz
    have hzr : ‖z‖ ≤ r := by simpa using hr hz
    have hzR : ‖z‖ < R k := lt_of_le_of_lt hzr hk
    have hzi : 0 ≤ z.im := hQ hz
    obtain ⟨h1, h2⟩ := bpco_img_decomp H hH _ (hv₀ k z hzi hzR)
    refine ⟨(aCoord H (v k z), proj H (v k z)), ⟨?_, h1⟩, h2.symm⟩
    have := hab k z hzi hzR
    have him : z.im ≤ r := (Complex.im_le_norm z).trans hzr
    constructor <;> [linarith [(abs_le.1 this).1]; linarith [(abs_le.1 this).2]]

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem bps_img {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (v : ℕ → ℂ → V n) (R : ℕ → ℝ)
    (hv : ∀ k, ContDiffOn ℝ 1 (v k) {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < R k → v k z ≠ 0)
    (hb : ∀ k, ∀ x : ℝ, x < R k → v k x ∈ energySurface H)
    (C : ℝ) (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → z.im < π → z.re < R k → gradNorm H (v k) z ≤ C) :
    ∃ K' : Set (V n), IsCompact K' ∧ K' ⊆ {y | y ≠ 0} ∧
      ∀ k, Set.MapsTo (v k) {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < R k} K' := by
  set D : ℕ → Set ℂ := fun k => {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < R k} with hD
  -- the a-coordinate bound
  have hab : ∀ k, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < R k →
      |aCoord H (v k z)| ≤ |C| * z.im := by
    intro k z hz hzπ hzR
    set y := z.im with hy
    rcases hz.lt_or_eq with hy0 | hy0
    · -- the vertical segment from z.re to z
      let γ : ℝ → ℂ := fun t => (z.re : ℂ) + (t : ℂ) * ((y : ℂ) * Complex.I)
      have hγre : ∀ t, (γ t).re = z.re := fun t => by simp [γ]
      have hγim : ∀ t, (γ t).im = t * y := fun t => by simp [γ]
      have hγD : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ D k := by
        intro t ht
        refine ⟨by rw [hγim]; exact mul_nonneg ht.1 hy0.le, ?_, by rw [hγre]; exact hzR⟩
        rw [hγim]
        nlinarith [ht.2, ht.1]
      have hγd : ∀ t, HasDerivAt γ ((y : ℂ) * Complex.I) t := by
        intro t
        have := ((hasDerivAt_id t).ofReal_comp.mul_const ((y : ℂ) * Complex.I)).const_add
          (z.re : ℂ)
        simpa [γ] using this
      let h : ℝ → ℝ := fun t => aCoord H (v k (γ t))
      -- continuity on [0, 1]
      have hcont : ContinuousOn h (Icc 0 1) := by
        intro t ht
        have hvc : ContinuousWithinAt (v k) (D k) (γ t) :=
          (hv k).continuousOn _ (hγD t ht)
        have hac : ContinuousAt (aCoord H) (v k (γ t)) :=
          (contDiffAt_aCoord_proj H hH _
            (hv₀ k _ (hγD t ht).1 (hγD t ht).2.1 (hγD t ht).2.2)).1.continuousAt
        have hvγ : ContinuousWithinAt (fun s => v k (γ s)) (Icc 0 1) t :=
          hvc.comp (hγd t).continuousAt.continuousWithinAt fun s hs => hγD s hs
        exact ContinuousAt.comp_continuousWithinAt (f := fun s => v k (γ s)) (x := t) hac hvγ
      -- derivative bound on (0, 1)
      have hint : ∀ t, 0 < t → t < 1 → 0 < (γ t).im ∧ (γ t).im < π ∧ (γ t).re < R k := by
        intro t ht0 ht1
        refine ⟨by rw [hγim]; exact mul_pos ht0 hy0, ?_, by rw [hγre]; exact hzR⟩
        rw [hγim]
        nlinarith
      have hderiv : ∀ t, 0 < t → t < 1 → HasDerivAt h
          (fderiv ℝ (fun w => aCoord H (v k w)) (γ t) ((y : ℂ) * Complex.I)) t := by
        intro t ht0 ht1
        have hU : IsOpen {z : ℂ | 0 < z.im ∧ z.im < π ∧ z.re < R k} :=
          (isOpen_lt continuous_const Complex.continuous_im).and
            ((isOpen_lt Complex.continuous_im continuous_const).and
              (isOpen_lt Complex.continuous_re continuous_const))
        have hmem : γ t ∈ {z : ℂ | 0 < z.im ∧ z.im < π ∧ z.re < R k} := hint t ht0 ht1
        have hγD' := hγD t ⟨ht0.le, ht1.le⟩
        have hvd : DifferentiableAt ℝ (v k) (γ t) :=
          ((hv k).differentiableOn (by simp) _ hγD').differentiableAt
            (Filter.mem_of_superset (hU.mem_nhds hmem) fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2⟩)
        have had : DifferentiableAt ℝ (aCoord H) (v k (γ t)) :=
          (contDiffAt_aCoord_proj H hH _ (hv₀ k _ hγD'.1 hγD'.2.1 hγD'.2.2)).1.differentiableAt
            (by simp)
        have hcd : DifferentiableAt ℝ (fun w => aCoord H (v k w)) (γ t) := had.comp _ hvd
        exact hcd.hasFDerivAt.comp_hasDerivAt t (hγd t)
      have hbound : ∀ t, 0 < t → t < 1 →
          ‖fderiv ℝ (fun w => aCoord H (v k w)) (γ t) ((y : ℂ) * Complex.I)‖ ≤ |C| * y := by
        intro t ht0 ht1
        obtain ⟨h1, h2, h3⟩ := hint t ht0 ht1
        have hg := hgrad k (γ t) h1 h2 h3
        have hle : ‖fderiv ℝ (fun w => aCoord H (v k w)) (γ t)‖ ≤ |C| := by
          refine le_trans ?_ (hg.trans (le_abs_self C))
          unfold gradNorm
          exact le_add_of_nonneg_right (norm_nonneg _)
        have hyI : ‖(y : ℂ) * Complex.I‖ = y := by
          simp [abs_of_pos hy0]
        calc _ ≤ ‖fderiv ℝ (fun w => aCoord H (v k w)) (γ t)‖ * ‖(y : ℂ) * Complex.I‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ |C| * y := by
              rw [hyI]; exact mul_le_mul_of_nonneg_right hle hy0.le
      -- mean value on [ε, 1]
      have hmv : ∀ ε ∈ Ioo (0 : ℝ) 1, |h 1| ≤ |h ε| + |C| * y := by
        intro ε hε
        have := norm_image_sub_le_of_norm_deriv_right_le_segment (a := ε) (b := 1) (f := h)
          (f' := fun t => fderiv ℝ (fun w => aCoord H (v k w)) (γ t) ((y : ℂ) * Complex.I))
          (C := |C| * y)
          (hcont.mono (Icc_subset_Icc hε.1.le le_rfl))
          (fun t ht => (hderiv t (lt_of_lt_of_le hε.1 ht.1) ht.2).hasDerivWithinAt)
          (fun t ht => hbound t (lt_of_lt_of_le hε.1 ht.1) ht.2) 1 ⟨hε.2.le, le_rfl⟩
        rw [Real.norm_eq_abs] at this
        have hCy : 0 ≤ |C| * y := mul_nonneg (abs_nonneg _) hy0.le
        have h3 : |C| * y * (1 - ε) ≤ |C| * y := by nlinarith [hε.1]
        have h4 := abs_sub_abs_le_abs_sub (h 1) (h ε)
        linarith
      -- let ε → 0
      have hh0 : h 0 = 0 := by
        have hγ0 : γ 0 = ((z.re : ℝ) : ℂ) := by simp [γ]
        have hmem : v k (z.re : ℂ) ∈ energySurface H := hb k z.re hzR
        simp only [h, hγ0]
        exact bpco_img_aCoord_of_mem H hH _ hmem
      have hlim : Tendsto (fun ε => |h ε| + |C| * y) (𝓝[>] 0) (𝓝 (|h 0| + |C| * y)) := by
        have hc : ContinuousWithinAt h (Ioo 0 1) 0 :=
          (hcont 0 ⟨le_rfl, zero_le_one⟩).mono Ioo_subset_Icc_self
        rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT one_pos] at hc
        exact (hc.abs).add_const _
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |h 1| ≤ |h ε| + |C| * y := by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε using hmv ε hε
      have hfin := ge_of_tendsto hlim hev
      rw [hh0, abs_zero, zero_add] at hfin
      have hγ1 : γ 1 = z := by
        apply Complex.ext <;> simp [γ, hy]
      simpa [h, hγ1] using hfin
    · -- z is real
      have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa [hy] using hy0.symm)
      have hmem : v k (z.re : ℂ) ∈ energySurface H := hb k z.re hzR
      rw [hzr, bpco_img_aCoord_of_mem H hH _ hmem, ← hy0]
      simp
  set S := energySurface H
  have hS : IsCompact S := isCompact_energySurface H hH
  refine ⟨(fun p : ℝ × V n => Real.exp (2 * p.1) • p.2) '' (Icc (-(|C| * π)) (|C| * π) ×ˢ S),
    (isCompact_Icc.prod hS).image (by fun_prop), ?_, ?_⟩
  · rintro _ ⟨⟨a, x⟩, ⟨-, hx⟩, rfl⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      have := hH.2.2 0 hx
      simp at this
    exact smul_ne_zero (Real.exp_pos _).ne' hx0
  · intro k z hz
    obtain ⟨hzi, hzπ, hzR⟩ := hz
    obtain ⟨h1, h2⟩ := bpco_img_decomp H hH _ (hv₀ k z hzi hzπ hzR)
    refine ⟨(aCoord H (v k z), proj H (v k z)), ⟨?_, h1⟩, h2.symm⟩
    have := hab k z hzi hzπ hzR
    have hle : |C| * z.im ≤ |C| * π := mul_le_mul_of_nonneg_left hzπ (abs_nonneg _)
    constructor <;> [linarith [(abs_le.1 this).1]; linarith [(abs_le.1 this).2]]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (v : ℕ → ℂ → V n) (R : ℕ → ℝ)
    (hv : ∀ k, ContDiffOn ℝ 1 (v k) {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < R k → v k z ≠ 0)
    (hb : ∀ k, ∀ x : ℝ, x < R k → v k x ∈ energySurface H)
    (C : ℝ) (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → z.im < π → z.re < R k → gradNorm H (v k) z ≤ C) :
    ∃ K' : Set (V n), IsCompact K' ∧ K' ⊆ {y | y ≠ 0} ∧
      ∀ k, Set.MapsTo (v k) {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < R k} K' :=
  bps_img H hH v R hv hv₀ hb C hgrad
