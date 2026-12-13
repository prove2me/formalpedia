-- Prove2me | solution 1 for RefractedLevy2010.Bridges.truncatedJumpExponentDrift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:30:03.970166+00:00
-- url     : https://prove2.me/submissions/a707abd4-3b09-4092-b9ea-1ae90aa57f45

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

open MeasureTheory Set Filter AvramDividend.Classical ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

theorem solution (ν : Measure ℝ) (hν : IsLevyMeasure ν) (c r θ : ℝ)
    (hr : 0<r) (hr₁ : r≤1) (hθ : 0≤θ) :
    let B := Iic (-r)
    let S := Ioo (-1:ℝ) 0 ∩ {z : ℝ | r ≤ |z|}
    let ρ := ν.restrict B
    (∫ y in Ioo (-1:ℝ) 0,y ∂ρ)=(∫ y in S,y ∂ν) ∧
    laplaceExponent c 0 ρ θ =
      (c-(∫ y in S,y ∂ν))*θ+(∫ y in B,Real.exp (θ*y)-1 ∂ν) := by
  intro B S ρ
  have hB : B ⊆ Iio 0 := fun x hx => (mem_Iic.mp hx).trans_lt (neg_neg_of_pos hr)
  have hFin : ν B<⊤ := by
    apply lt_of_le_of_lt (measure_mono (show B ⊆ {x : ℝ | r ≤ |x|} from fun x hx => ?_))
      (hν.measure_setOf_abs_ge_lt_top hr)
    change r ≤ |x|
    have h₁ : x ≤ -r := hx
    rw [abs_of_neg (hB hx)]
    linarith
  have hρ : IsFiniteMeasure ρ := ⟨by rw [Measure.restrict_apply_univ]; exact hFin⟩
  have hS : Ioo (-1:ℝ) 0 ∩ B = S := by
    ext y
    constructor
    · rintro ⟨hy,hb⟩
      exact ⟨hy,by rw [mem_setOf_eq,abs_of_neg hy.2]; exact le_neg.mp (mem_Iic.mp hb)⟩
    · rintro ⟨hy,hb⟩
      refine ⟨hy,?_⟩
      rw [mem_setOf_eq,abs_of_neg hy.2] at hb
      exact le_neg.mpr hb
  have eS : (∫ y in Ioo (-1:ℝ) 0,y ∂ρ) = ∫ y in S,y ∂ν := by
    rw [show ρ=ν.restrict B from rfl,Measure.restrict_restrict measurableSet_Ioo,hS]
  refine ⟨eS,?_⟩
  have hBae : ∀ᵐ y ∂ρ,y∈B := ae_restrict_mem measurableSet_Iic
  have hNae : ∀ᵐ y ∂ρ,y<0 := hBae.mono fun y hy => hB hy
  have hρR : ρ.restrict (Iio 0) = ρ := by
    rw [show ρ=ν.restrict B from rfl,Measure.restrict_restrict measurableSet_Iio,inter_eq_right.mpr hB]
  let f (y : ℝ) := Real.exp (θ*y)-1
  let g (y : ℝ) := (Ioo (-1:ℝ) 1).indicator (fun _ => (1:ℝ)) y
  have hf : Integrable f ρ := by
    apply (integrable_const (1:ℝ)).mono' (((measurable_id.const_mul θ).exp.sub_const 1).aestronglyMeasurable)
    filter_upwards [hNae] with y hy
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ hy.le)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (by dsimp [f]; constructor <;> linarith [Real.exp_pos (θ*y)])
  have hLeg : Integrable ((Ioo (-1:ℝ) 0).indicator (fun y : ℝ => y)) ρ := by
    apply (integrable_const (1:ℝ)).mono' (measurable_id.indicator measurableSet_Ioo).aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    by_cases hb : y ∈ Ioo (-1:ℝ) 0
    · rw [indicator_of_mem hb,Real.norm_eq_abs]
      exact abs_le.mpr ⟨hb.1.le,(hb.2.trans zero_lt_one).le⟩
    · rw [indicator_of_notMem hb,norm_zero]; norm_num
  have he : (fun y => θ*y*g y) =ᵐ[ρ] fun y => θ*(Ioo (-1:ℝ) 0).indicator (fun y : ℝ => y) y := by
    filter_upwards [hNae] with y hy
    by_cases h : -1<y
    · have h₀ : y∈Ioo (-1:ℝ) 0 := ⟨h,hy⟩
      have h₁ : y∈Ioo (-1:ℝ) 1 := ⟨h,hy.trans zero_lt_one⟩
      simp [g,indicator_of_mem h₀,indicator_of_mem h₁]
    · have h₀ : y∉Ioo (-1:ℝ) 0 := fun hh => h hh.1
      have h₁ : y∉Ioo (-1:ℝ) 1 := fun hh => h hh.1
      simp [g,indicator_of_notMem h₀,indicator_of_notMem h₁]
  have hi : Integrable (fun y => θ*y*g y) ρ := (hLeg.const_mul θ).congr he.symm
  unfold laplaceExponent
  rw [hρR]
  change c*θ+(0:ℝ)^2*θ^2/2+(∫ y,f y-θ*y*g y ∂ρ)=_
  rw [integral_sub hf hi,integral_congr_ae he,integral_const_mul,integral_indicator measurableSet_Ioo,eS]
  change c*θ+0^2*θ^2/2+((∫ y in B,f y ∂ν)-θ*(∫ y in S,y ∂ν))=_
  ring
