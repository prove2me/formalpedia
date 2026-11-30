-- Prove2me | solution 1 for FiniteEnergyPlane.eLpNorm_fderiv_le_of_lipschitzWith
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T17:03:36.642863+00:00
-- url     : https://prove2.me/submissions/a9c34ff3-22be-4538-87af-ab4cbb00def9

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Theorems.hex_d3.hex_8b.Thm_JHolomorphic_eLpNorm_weakPartials_le_of_hasCompactSupport
import Theorems.hex_e3.hex_98.Thm_JHolomorphic_hasWeakPartialsOn_univ_of_lipschitzWith
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator



namespace FiniteEnergyPlane

open MeasureTheory
open scoped NNReal ENNReal

/-- For `1 < p < ∞` there is `C` such that every Lipschitz `f : ℂ → ℂ` with compact support
satisfies `‖Df‖_{L^p(ℂ)} ≤ C ‖∂ₛf + i ∂ₜf‖_{L^p(ℂ)}` (pointwise derivatives, `0` where `f` is not
differentiable). -/
theorem eLpNorm_fderiv_le_of_lipschitzWith_aux (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (K : ℝ≥0) (f : ℂ → ℂ), LipschitzWith K f → HasCompactSupport f →
      eLpNorm (fun z => fderiv ℝ f z) (ENNReal.ofReal p) volume ≤
        C * eLpNorm (fun z => fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)
          (ENNReal.ofReal p) volume := by
  set J₀ : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ with hJ₀def
  have hJ₀ : J₀.comp J₀ = -ContinuousLinearMap.id ℝ ℂ := by
    ext x <;> simp [J₀, ← mul_assoc]
  obtain ⟨C₀, hC₀⟩ := JHolomorphic.eLpNorm_weakPartials_le_of_hasCompactSupport (E := ℂ) p hp J₀ hJ₀
  refine ⟨C₀.toNNReal, fun K f hf hfc => ?_⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  -- the partials
  set fs : ℂ → ℂ := fun z => fderiv ℝ f z 1
  set ft : ℂ → ℂ := fun z => fderiv ℝ f z Complex.I
  have hfs_meas : Measurable fs := measurable_fderiv_apply_const ℝ f 1
  have hft_meas : Measurable ft := measurable_fderiv_apply_const ℝ f Complex.I
  have hbd : ∀ z (v : ℂ), ‖fderiv ℝ f z v‖ ≤ K * ‖v‖ := fun z v =>
    ((fderiv ℝ f z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
  have hfs_mem : MemLp fs (ENNReal.ofReal p) volume :=
    (hfc.fderiv_apply (𝕜 := ℝ) 1).memLp_of_bound hfs_meas.aestronglyMeasurable (K * ‖(1 : ℂ)‖)
      (Filter.Eventually.of_forall fun z => hbd z 1)
  have hft_mem : MemLp ft (ENNReal.ofReal p) volume :=
    (hfc.fderiv_apply (𝕜 := ℝ) Complex.I).memLp_of_bound hft_meas.aestronglyMeasurable
      (K * ‖Complex.I‖) (Filter.Eventually.of_forall fun z => hbd z Complex.I)
  -- weak partials of `f`
  have hre : LipschitzWith K (fun z => (f z).re) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    calc dist (f x).re (f y).re ≤ dist (f x) (f y) := by
          rw [Real.dist_eq, Complex.dist_eq, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
      _ ≤ K * dist x y := hf.dist_le_mul x y
  have him : LipschitzWith K (fun z => (f z).im) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    calc dist (f x).im (f y).im ≤ dist (f x) (f y) := by
          rw [Real.dist_eq, Complex.dist_eq, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
      _ ≤ K * dist x y := hf.dist_le_mul x y
  have hwre := JHolomorphic.hasWeakPartialsOn_univ_of_lipschitzWith hre
  have hwim := JHolomorphic.hasWeakPartialsOn_univ_of_lipschitzWith him
  have hdiff := hf.ae_differentiableAt (μ := volume)
  have hre_d : ∀ z, DifferentiableAt ℝ f z → ∀ v : ℂ,
      fderiv ℝ (fun z => (f z).re) z v = (fderiv ℝ f z v).re ∧
      fderiv ℝ (fun z => (f z).im) z v = (fderiv ℝ f z v).im := by
    intro z hz v
    have h1 := (Complex.reCLM.hasFDerivAt.comp z hz.hasFDerivAt).fderiv
    have h2 := (Complex.imCLM.hasFDerivAt.comp z hz.hasFDerivAt).fderiv
    constructor
    · change fderiv ℝ (Complex.reCLM ∘ f) z v = _
      rw [h1]; rfl
    · change fderiv ℝ (Complex.imCLM ∘ f) z v = _
      rw [h2]; rfl
  have hweak : JHolomorphic.HasWeakPartialsOn Set.univ f fs ft := by
    intro φ hφ hφc hφU
    have hφcont : Continuous φ := hφ.continuous
    have hdφ : ∀ v : ℂ, Continuous fun z => fderiv ℝ φ z v := fun v =>
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have key : ∀ (v : ℂ) (g : ℂ → ℂ), Measurable g → (∀ z, ‖g z‖ ≤ K * ‖v‖) →
        (∀ᵐ z, (fderiv ℝ (fun z => (f z).re) z v) = (g z).re) →
        (∀ᵐ z, (fderiv ℝ (fun z => (f z).im) z v) = (g z).im) →
        (∫ z, fderiv ℝ φ z v • (fun z => (f z).re) z = -∫ z, φ z • fderiv ℝ (fun z => (f z).re) z v) →
        (∫ z, fderiv ℝ φ z v • (fun z => (f z).im) z = -∫ z, φ z • fderiv ℝ (fun z => (f z).im) z v) →
        ∫ z, fderiv ℝ φ z v • f z = -∫ z, φ z • g z := by
      intro v g hg hgb hgre hgim h1 h2
      have hI1 : Integrable (fun z => fderiv ℝ φ z v • f z) := by
        apply Continuous.integrable_of_hasCompactSupport ((hdφ v).smul hf.continuous)
        exact (hφc.fderiv_apply (𝕜 := ℝ) v).smul_right
      have hI2 : Integrable (fun z => φ z • g z) := by
        have : HasCompactSupport (fun z => φ z • g z) := hφc.smul_right
        exact this.memLp_of_bound (p := 1) ((hφcont.aestronglyMeasurable).smul
          hg.aestronglyMeasurable) ((⨆ z, ‖φ z‖) * (K * ‖v‖)) (Filter.Eventually.of_forall
          fun z => by
            rw [norm_smul]
            exact mul_le_mul (le_ciSup (hφcont.norm.bddAbove_range_of_hasCompactSupport
              hφc.norm) z) (hgb z) (norm_nonneg _) ((norm_nonneg _).trans (le_ciSup
              (hφcont.norm.bddAbove_range_of_hasCompactSupport hφc.norm) z))) |> memLp_one_iff_integrable.1
      apply Complex.ext
      · rw [← RCLike.re_eq_complex_re, ← integral_re hI1, map_neg, ← integral_re hI2]
        simp only [RCLike.re_eq_complex_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        simp only [smul_eq_mul] at h1
        rw [h1]; congr 1
        refine integral_congr_ae ?_
        filter_upwards [hgre] with z hz
        simp [hz]
      · rw [← RCLike.im_eq_complex_im, ← integral_im hI1, map_neg, ← integral_im hI2]
        simp only [RCLike.im_eq_complex_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        simp only [smul_eq_mul] at h2
        rw [h2]; congr 1
        refine integral_congr_ae ?_
        filter_upwards [hgim] with z hz
        simp [hz]
    have hs := hwre φ hφ hφc hφU
    have ht := hwim φ hφ hφc hφU
    refine ⟨key 1 fs hfs_meas (fun z => hbd z 1) ?_ ?_ hs.1 ht.1,
      key Complex.I ft hft_meas (fun z => hbd z Complex.I) ?_ ?_ hs.2 ht.2⟩
    · filter_upwards [hdiff] with z hz using (hre_d z hz 1).1
    · filter_upwards [hdiff] with z hz using (hre_d z hz 1).2
    · filter_upwards [hdiff] with z hz using (hre_d z hz Complex.I).1
    · filter_upwards [hdiff] with z hz using (hre_d z hz Complex.I).2
  have hmain := hC₀ Set.univ isOpen_univ f fs ft hf.continuous hfc (by simp) hweak
    (by simpa using hfs_mem) (by simpa using hft_mem)
  simp only [Measure.restrict_univ] at hmain
  -- `‖Df‖ ≤ ‖fₛ‖ + ‖fₜ‖`
  have hpt : ∀ z, ‖fderiv ℝ f z‖ ≤ ‖‖fs z‖ + ‖ft z‖‖ := by
    intro z
    rw [Real.norm_of_nonneg (by positivity)]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    rw [hv, map_add, map_smul, map_smul]
    have hre_le : |v.re| ≤ ‖(v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I‖ := by
      rw [← hv]; exact Complex.abs_re_le_norm v
    have him_le : |v.im| ≤ ‖(v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I‖ := by
      rw [← hv]; exact Complex.abs_im_le_norm v
    calc ‖v.re • fderiv ℝ f z 1 + v.im • fderiv ℝ f z Complex.I‖
        ≤ |v.re| * ‖fs z‖ + |v.im| * ‖ft z‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (‖fs z‖ + ‖ft z‖) * ‖(v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I‖ := by
          nlinarith [norm_nonneg (fs z), norm_nonneg (ft z)]
  calc eLpNorm (fun z => fderiv ℝ f z) (ENNReal.ofReal p) volume
      ≤ eLpNorm (fun z => ‖fs z‖ + ‖ft z‖) (ENNReal.ofReal p) volume :=
        eLpNorm_mono_ae (Filter.Eventually.of_forall hpt)
    _ ≤ eLpNorm (fun z => ‖fs z‖) (ENNReal.ofReal p) volume +
          eLpNorm (fun z => ‖ft z‖) (ENNReal.ofReal p) volume :=
        eLpNorm_add_le hfs_meas.norm.aestronglyMeasurable hft_meas.norm.aestronglyMeasurable hp1
    _ = eLpNorm fs (ENNReal.ofReal p) volume + eLpNorm ft (ENNReal.ofReal p) volume := by
        rw [eLpNorm_norm, eLpNorm_norm]
    _ ≤ ENNReal.ofReal C₀ * eLpNorm (fun z => fs z + J₀ (ft z)) (ENNReal.ofReal p) volume := hmain
    _ = (C₀.toNNReal : ℝ≥0∞) *
          eLpNorm (fun z => fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)
            (ENNReal.ofReal p) volume := by
        rfl

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory
open scoped NNReal ENNReal

theorem solution (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (K : ℝ≥0) (f : ℂ → ℂ), LipschitzWith K f → HasCompactSupport f →
      eLpNorm (fun z => fderiv ℝ f z) (ENNReal.ofReal p) volume ≤
        C * eLpNorm (fun z => fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)
          (ENNReal.ofReal p) volume :=
  eLpNorm_fderiv_le_of_lipschitzWith_aux p hp
