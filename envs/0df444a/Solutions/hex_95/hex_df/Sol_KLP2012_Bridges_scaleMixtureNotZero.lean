-- Prove2me | solution 1 for KLP2012.Bridges.scaleMixtureNotZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:31:59.038644+00:00
-- url     : https://prove2.me/submissions/7442e5a0-19fd-4b7b-ba44-dc6a0bfb3a10

import Mathlib
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_8d.hex_ab.Thm_KLP2012_Bridges_levyExponentPositiveSecondDifference
open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬X.HasMonotonePaths)
    (q p A : ℝ) (hp : 0≤p) (hA : 0<A) (hDom : ∀ θ>p,q<X.ψ θ)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) (μ : Measure ℝ)
    (hM : ∀ x>0,W x=A*Real.exp (p*x) - ∫ t in Ioi (0:ℝ), Real.exp (-x*t) ∂μ) :
    0<μ (Ioi 0) := by
  by_contra h0
  have hμ : μ (Ioi (0:ℝ))=0 := le_antisymm (le_of_not_gt h0) bot_le
  have hWE (x : ℝ) (hx : 0<x) : W x=A*Real.exp (p*x) := by
    rw [hM x hx, setIntegral_measure_zero _ hμ,sub_zero]
  have hLin (θ : ℝ) (ht : p<θ) : X.ψ θ=q+(θ-p)/A := by
    have hL := (hW.2.2.2.2 θ (hp.trans ht.le) (hDom θ ht)).2
    have H : ((X.ψ θ-q)⁻¹)=A/(θ-p) := by
      rw [← hL,setIntegral_congr_fun measurableSet_Ioi (g := fun y=>A*Real.exp ((p-θ)*y))
        (fun y hy=>by
          rw [hWE y hy,mul_left_comm,← Real.exp_add]
          congr 2
          ring),integral_const_mul,integral_exp_mul_Ioi (sub_neg.mpr ht) 0]
      simp only [mul_zero,Real.exp_zero,one_div,div_eq_mul_inv]
      rw [show p-θ= -(θ-p) by ring,inv_neg]
      ring
    have hh := congrArg Inv.inv H
    rw [inv_inv,inv_div] at hh
    linarith
  have ha := hLin (p+1) (by linarith)
  have hb := hLin (p+1+1) (by linarith)
  have hc := hLin (p+1+2) (by linarith)
  have hh := KLP2012.Bridges.levyExponentPositiveSecondDifference X hX (p+1) (by linarith)
  rw [ha,hb,hc] at hh
  have Z : (q+(p+1+2-p)/A)+(q+(p+1-p)/A)-2*(q+(p+1+1-p)/A)=0 := by ring
  linarith
