-- Prove2me | solution 1 for RefractedLevy2010.Bridges.hazardKernelCompactProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:42:34.116015+00:00
-- url     : https://prove2.me/submissions/e139c100-bbe0-4a95-ad76-6abe40ab1706

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem solution (F : ℝ → ℝ → ℝ) (k A E : ℝ → ℝ) (a b C : ℝ)
    (hFm : Measurable (Function.uncurry F)) (hkm : Measurable k) (hAm : Measurable A)
    (hAn : ∀ y,0≤A y) (hC : 0≤C)
    (hK : IntegrableOn k (Ioc a b)) (hE : IntegrableOn (fun y => E y*A y) (Ioi 0))
    (hD : ∀ x∈Ioc a b,∀ y>0,|F x y|≤C*E y) :
    Integrable (fun p : ℝ × ℝ => k p.1*F p.1 p.2*A p.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let g := fun p : ℝ × ℝ => (C*|k p.1|)*(E p.2*A p.2)
  have hi : Integrable g (μ.prod ν) := (hK.abs.const_mul C).mul_prod hE
  refine hi.mono' (((hkm.comp measurable_fst).mul hFm).mul
    (hAm.comp measurable_snd)).aestronglyMeasurable ?_
  have hp : ∀ᵐ p ∂μ.prod ν,p.1∈Ioc a b ∧ p.2∈Ioi (0:ℝ) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
      (ae_restrict_mem measurableSet_Ioc), (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae
      (ae_restrict_mem measurableSet_Ioi)] with p hx hy
    exact ⟨hx,hy⟩
  filter_upwards [hp] with p hp
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hAn p.2),g]
  have hx := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hD _ hp.1 _ hp.2) (abs_nonneg (k p.1))) (hAn p.2)
  exact hx.trans_eq (by ring)
