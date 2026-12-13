-- Prove2me | solution 1 for RefractedLevy2010.Bridges.negativeTailScaleKernelLaplaceWithProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:42:06.741974+00:00
-- url     : https://prove2.me/submissions/b15542a7-1e1e-472c-aa20-3983e021da7a

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d7.hex_3c.Thm_RefractedLevy2010_Bridges_positiveScaleShiftLaplace

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal
noncomputable section

theorem solution (W A : ℝ → ℝ) (hWm : Measurable W) (hAm : Measurable A)
    (hWn : ∀ z,0≤W z) (hAn : ∀ z,0≤A z) (hW0 : ∀ z<0,W z=0) (hWmon : Monotone W)
    (r θ : ℝ) (hr : 0<r) (hθ : 0<θ)
    (hL : IntegrableOn (fun x => Real.exp (-θ*x)*W x) (Ioi 0))
    (hA₁ : IntegrableOn (fun y => (Real.exp (-r*y)-Real.exp (-(r+θ)*y))*A y) (Ioi 0))
    (hA₂ : IntegrableOn (fun y => (Real.exp (-θ*y)-Real.exp (-(r+θ)*y))*A y) (Ioi 0)) :
    let H (x : ℝ) := ∫ y in Ioi (0:ℝ),(Real.exp (-r*y)*W x-W (x-y))*A y
    Integrable (fun p : ℝ × ℝ => Real.exp (-θ*p.1)*(Real.exp (-r*p.2)*W p.1-W (p.1-p.2))*A p.2)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) ∧
    IntegrableOn (fun x => Real.exp (-θ*x)*H x) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ),Real.exp (-θ*x)*H x)
      = tailLaplace W θ 0*(∫ y in Ioi (0:ℝ),(Real.exp (-r*y)-Real.exp (-θ*y))*A y) := by
  intro H
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let L := tailLaplace W θ 0
  let e (s y : ℝ) := Real.exp (-s*y)
  let C₁ (y : ℝ) := (e r y-e (r+θ) y)*A y
  let C₂ (y : ℝ) := (e θ y-e (r+θ) y)*A y
  let F₁ (p : ℝ × ℝ) := A p.2 * (e r p.2 * (e θ p.1 * W p.1 - e θ p.1 * W (p.1-p.2)))
  let F₂ (p : ℝ × ℝ) := A p.2 * ((1-e r p.2) * (e θ p.1 * W (p.1-p.2)))
  have he (s : ℝ) : Measurable (e s) := ((measurable_id.const_mul (-s)).exp)
  have hf1 : Measurable F₁ := by
    dsimp only [F₁]
    exact (hAm.comp measurable_snd).mul ((he r |>.comp measurable_snd).mul
      (((he θ).comp measurable_fst).mul (hWm.comp measurable_fst) |>.sub
        (((he θ).comp measurable_fst).mul (hWm.comp (measurable_fst.sub measurable_snd)))))
  have hf2 : Measurable F₂ := by
    dsimp only [F₂]
    exact (hAm.comp measurable_snd).mul ((measurable_const.sub ((he r).comp measurable_snd)).mul
      (((he θ).comp measurable_fst).mul (hWm.comp (measurable_fst.sub measurable_snd))))
  have hCol (y : ℝ) (hy : 0<y) :
      (Integrable (fun x => F₁ (x,y)) μ ∧ (∫ x,F₁ (x,y) ∂μ)=L*C₁ y) ∧
      (Integrable (fun x => F₂ (x,y)) μ ∧ (∫ x,F₂ (x,y) ∂μ)=L*C₂ y) := by
    obtain ⟨hs,ht⟩ := Bridges.positiveScaleShiftLaplace W hW0 θ y hy.le hL
    have hfs : Integrable (fun x => e θ x * W (x-y)) μ := hs
    have hfl : Integrable (fun x => e θ x * W x) μ := hL
    have hEq : (∫ x,e θ x*W (x-y) ∂μ)=e θ y*L := ht
    have hp : e r y*e θ y=e (r+θ) y := by unfold e; rw [← Real.exp_add]; congr 1; ring
    constructor
    · refine ⟨((hfl.sub hfs).const_mul (e r y)).const_mul (A y),?_⟩
      simp only [F₁]
      rw [integral_const_mul,integral_const_mul,integral_sub hfl hfs,hEq]
      change A y*(e r y*(L-e θ y*L))=_
      dsimp only [C₁]
      rw [← hp]
      ring
    · refine ⟨(hfs.const_mul (1-e r y)).const_mul (A y),?_⟩
      simp only [F₂]
      rw [integral_const_mul,integral_const_mul,hEq]
      dsimp only [C₂]
      rw [← hp]
      ring
  have hI₁ : Integrable F₁ (μ.prod μ) := by
    refine (integrable_prod_iff' hf1.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
      exact (hCol y hy).1.1
    · apply (hA₁.const_mul L).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
      have h (x : ℝ) : 0≤F₁ (x,y) := mul_nonneg (hAn y) (mul_nonneg (Real.exp_nonneg _)
        (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (hWmon (sub_le_self x hy.le)) (Real.exp_nonneg _))))
      simp_rw [Real.norm_eq_abs,abs_of_nonneg (h _)]
      exact (hCol y hy).1.2.symm
  have hI₂ : Integrable F₂ (μ.prod μ) := by
    refine (integrable_prod_iff' hf2.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
      exact (hCol y hy).2.1
    · apply (hA₂.const_mul L).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
      have h (x : ℝ) : 0≤F₂ (x,y) := mul_nonneg (hAn y)
        (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hy.le)))
          (mul_nonneg (Real.exp_nonneg _) (hWn (x-y))))
      simp_rw [Real.norm_eq_abs,abs_of_nonneg (h _)]
      exact (hCol y hy).2.2.symm
  let B (x y : ℝ) := (e r y*W x-W (x-y))*A y
  have hE (x y : ℝ) : e θ x*B x y=(F₁-F₂) (x,y) := by dsimp [B,F₁,F₂]; ring
  have hP : Integrable (fun p : ℝ × ℝ => e θ p.1*B p.1 p.2) (μ.prod μ) :=
    (hI₁.sub hI₂).congr (Eventually.of_forall fun p => (hE _ _).symm)
  have hForm (x : ℝ) : (∫ y,e θ x*B x y ∂μ)=e θ x*H x := integral_const_mul _ _
  have hInt := hP.integral_prod_left
  change Integrable (fun x => ∫ y,e θ x*B x y ∂μ) μ at hInt
  simp_rw [hForm] at hInt
  refine ⟨?_,hInt,?_⟩
  · exact hP.congr (Eventually.of_forall fun p => by dsimp [B,e]; ring)
  change (∫ x,e θ x*H x ∂μ)=L*(∫ y,(e r y-e θ y)*A y ∂μ)
  simp_rw [← hForm]
  rw [integral_integral_swap hP]
  have hColEq : (fun y => ∫ x,e θ x*B x y ∂μ) =ᵐ[μ] fun y => L*C₁ y-L*C₂ y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
    simp_rw [hE,Pi.sub_apply]
    rw [integral_sub (hCol y hy).1.1 (hCol y hy).2.1,(hCol y hy).1.2,(hCol y hy).2.2]
  rw [integral_congr_ae hColEq]
  simp_rw [← mul_sub,(show ∀ y,C₁ y-C₂ y=(e r y-e θ y)*A y from fun y => by dsimp [C₁,C₂]; ring)]
  rw [integral_const_mul]
