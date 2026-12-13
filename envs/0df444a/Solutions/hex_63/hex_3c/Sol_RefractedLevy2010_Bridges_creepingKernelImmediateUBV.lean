-- Prove2me | solution 1 for RefractedLevy2010.Bridges.creepingKernelImmediateUBV
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:41:25.817433+00:00
-- url     : https://prove2.me/submissions/ecf9fa55-c3c2-411b-82ac-f939923ec949

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q : ℝ) (hδ : Standing X δ) (hq : 0<q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (r : ℝ) (hb : 0≤b) (hU : ¬X.BoundedVariation) :
    z W V q δ b 0 - q*tailLaplace W r b/tailLaplace (deriv W) r b*w W V δ b 0 0 -
      (∫⁻ y,ENNReal.ofReal (downDensity W V δ b r 0 y) * X.ν (Iio 0 ∩ {z | y+z<0})).toReal = 1 := by
  have hWz : W 0=0 := by
    simpa only [if_neg hU] using
      Bridges.scaleOriginExactWithoutStanding X (fun h => hU h.1) q hq.le W hW
  have hI (f : ℝ → ℝ) : (∫ y in b..(0:ℝ),V (-y)*f y)=0 := by
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hb]
    have he : (fun y => V (-y)*f y) =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 b)] fun _ => 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with y hy
      rw [hV.1 _ (neg_neg_of_pos hy.1),zero_mul]
    simp [integral_congr_ae he]
  have hw (y : ℝ) : w W V δ b 0 y=W (-y) := by
    unfold w
    rw [zero_sub]
    simpa only [hI,mul_zero,add_zero,zero_sub] using
      congrArg (fun g => W (-y)+δ*g) (hI (fun z => deriv W (z-y)))
  have hz : z W V q δ b 0=1 := by
    unfold z Z
    simp only [zero_sub,intervalIntegral.integral_same,mul_zero,add_zero,hI]
  have hD (y : ℝ) (hy : y≠0) : downDensity W V δ b r 0 y=0 := by
    by_cases hp : 0≤y
    · have hyp : 0<y := lt_of_le_of_ne hp hy.symm
      unfold downDensity
      simp only [if_pos hp,hw,neg_zero,hWz,zero_div,zero_mul,zero_sub]
      unfold kernel
      rw [hw,zero_sub,hV.1 _ (neg_neg_of_pos hyp),hW.1 _ (neg_neg_of_pos hyp)]
      simp
    · simp [downDensity,hp]
  have he : (fun y : ℝ => ENNReal.ofReal (downDensity W V δ b r 0 y)*
      X.ν (Iio 0 ∩ {z | y+z<0})) =ᵐ[(volume : Measure ℝ)] fun _ => 0 := by
    have H : ∀ᵐ y ∂(volume : Measure ℝ),y≠0 := ae_iff.mpr (by simp)
    filter_upwards [H] with y hy
    simp [hD y hy]
  rw [hz,hw 0,neg_zero,hWz,lintegral_congr_ae he]
  simp
