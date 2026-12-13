-- Prove2me | solution 1 for RefractedLevy2010.Bridges.gaussianGeneratorWeightedDomination
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:06:00.76026+00:00
-- url     : https://prove2.me/submissions/ecaa3f07-5faf-4d59-bf64-00d78140b845

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (W : ℝ → ℝ) (hW : Monotone W) (hn : ∀ x,0≤W x)
    (q r ε x : ℝ) (hq : 0≤q) (hε : 0<ε) (hε₁ : ε≤1)
    (hFin : X.ν (Iic (-ε))<⊤)
    (hGen : X.generator W x-q*W x=0) :
    let α := X.σ^2/2
    let E := Real.exp (-r*x)
    let L := (X.ν (Iic (-ε))).toReal
    ENNReal.ofReal α*ENNReal.ofReal (E*|iteratedDeriv 2 W x|) ≤
      ENNReal.ofReal (E*((q+L)*W x+(|X.c|+L)*|deriv W x|)) +
        (∫⁻ y in Ioo (-ε) 0, ENNReal.ofReal (E*|W (x+y)-W x-deriv W x*y|) ∂X.ν) := by
  intro α E L
  let J := SpectrallyNegativeLevy.generatorIntegrand W x
  let a := ∫ y in Iio (0:ℝ),J y ∂X.ν
  have hEq : α*iteratedDeriv 2 W x=q*W x-X.c*deriv W x-a := by
    change α*iteratedDeriv 2 W x+X.c*deriv W x+a-q*W x=0 at hGen
    linarith
  have hα : 0≤α := by dsimp [α]; positivity
  have hE : 0≤E := Real.exp_nonneg _
  have hBase : 0≤E*(q*W x+|X.c| *|deriv W x|) :=
    mul_nonneg hE (add_nonneg (mul_nonneg hq (hn _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hTriangle : α*|iteratedDeriv 2 W x| ≤ q*W x+|X.c| *|deriv W x| +|a| := by
    have H : α * |iteratedDeriv 2 W x|=|q*W x-X.c*deriv W x-a| := by
      rw [← hEq,abs_mul,abs_of_nonneg hα]
    rw [H]
    have hh := abs_sub (q*W x-X.c*deriv W x) a
    have h2 := abs_sub (q*W x) (X.c*deriv W x)
    rw [abs_of_nonneg (mul_nonneg hq (hn _)),abs_mul] at h2
    exact hh.trans (add_le_add_left h2 _)
  have hSmall (y : ℝ) (hy : y∈Ioo (-ε) 0) : J y=W (x+y)-W x-deriv W x*y := by
    have hY : y∈Ioo (-1:ℝ) 1 := ⟨by linarith [hy.1],hy.2.trans zero_lt_one⟩
    simp [J,SpectrallyNegativeLevy.generatorIntegrand,hY]
  have hBig (y : ℝ) (hy : y∈Iic (-ε)) : |J y|≤W x+|deriv W x| := by
    have hneg : y<0 := (mem_Iic.mp hy).trans_lt (neg_neg_of_pos hε)
    have hmono : W (x+y)≤W x := hW (by linarith)
    have hB : |W (x+y)-W x|≤W x := by
      rw [abs_of_nonpos (sub_nonpos.mpr hmono)]
      linarith [hn (x+y)]
    by_cases H : y∈Ioo (-1:ℝ) 1
    · have hAbs : |y|≤1 := by rw [abs_of_neg hneg]; linarith [H.1]
      simp only [J,SpectrallyNegativeLevy.generatorIntegrand,indicator_of_mem H,Pi.one_apply,mul_one]
      refine (abs_sub _ _).trans (add_le_add hB ?_)
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hAbs (abs_nonneg (deriv W x))
    · simp only [J,SpectrallyNegativeLevy.generatorIntegrand,indicator_of_notMem H,mul_zero,sub_zero]
      exact hB.trans (le_add_of_nonneg_right (abs_nonneg _))
  have hA : ENNReal.ofReal (E*|a|) ≤
      ENNReal.ofReal (E*L*(W x+|deriv W x|))+
      (∫⁻ y in Ioo (-ε) 0,ENNReal.ofReal (E*|W (x+y)-W x-deriv W x*y|) ∂X.ν) := by
    let U := Iio (0:ℝ)
    let S := Ioo (-ε) 0
    let B := Iic (-ε)
    have hs : B ∪ S=U := by
      ext y
      simp only [B,S,U,mem_union,mem_Iic,mem_Ioo,mem_Iio]
      constructor
      · rintro (h|h)
        · linarith
        · exact h.2
      · intro h
        by_cases h' : y≤-ε
        · exact Or.inl h'
        · exact Or.inr ⟨lt_of_not_ge h',h⟩
    have hd : Disjoint B S := disjoint_left.mpr fun _ h₁ h₂ => h₂.1.not_ge h₁
    let g (y : ℝ) := E*J y
    have H : ENNReal.ofReal (E*|a|) ≤ ∫⁻ y in U,ENNReal.ofReal |g y| ∂X.ν := by
      rw [show E*|a|=|∫ y in U,g y ∂X.ν| from by
        rw [show (∫ y in U,g y ∂X.ν)=E*a from integral_const_mul _ _]; rw [abs_mul,abs_of_nonneg hE]]
      simpa only [Real.enorm_eq_ofReal_abs,Real.norm_eq_abs] using
        (enorm_integral_le_lintegral_enorm (μ := X.ν.restrict U) g)
    refine H.trans ?_
    rw [← hs,lintegral_union measurableSet_Ioo hd]
    apply add_le_add
    · have hC : ENNReal.ofReal (E*L*(W x+|deriv W x|)) =
          ENNReal.ofReal (E*(W x+|deriv W x|))*X.ν B := by
        rw [show E*L*(W x+|deriv W x|)=E*(W x+|deriv W x|)*L by ring,
          ENNReal.ofReal_mul (mul_nonneg hE (add_nonneg (hn _) (abs_nonneg _))),ENNReal.ofReal_toReal hFin.ne]
      rw [hC,← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Iic (μ := X.ν)] with y hy
      rw [show g y=E*J y from rfl,abs_mul,abs_of_nonneg hE]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hBig y hy) hE)
    · exact (lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun y hy=>by
        rw [show g y=E*J y from rfl,abs_mul,abs_of_nonneg hE,hSmall y hy])).le
  rw [← ENNReal.ofReal_mul hα,show α*(E*|iteratedDeriv 2 W x|)=E*(α*|iteratedDeriv 2 W x|) by ring]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hTriangle hE)).trans ?_
  rw [mul_add,ENNReal.ofReal_add hBase (mul_nonneg hE (abs_nonneg _))]
  refine (add_le_add_right hA _).trans_eq ?_
  rw [← add_assoc,← ENNReal.ofReal_add hBase (mul_nonneg (mul_nonneg hE ENNReal.toReal_nonneg) (add_nonneg (hn _) (abs_nonneg _)))]
  congr 2
  ring
