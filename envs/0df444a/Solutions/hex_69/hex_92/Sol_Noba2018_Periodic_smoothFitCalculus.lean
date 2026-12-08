-- Prove2me | solution 1 for Noba2018.Periodic.smoothFitCalculus
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:14:51.8781+00:00
-- url     : https://prove2.me/submissions/fd443588-bb19-43a2-a254-121c4b32eb2c

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (W : ℝ → ℝ)
    (hW : ∀ b > 0, HasDerivAt W (deriv W b) b)
    (hdW : ∀ b > 0, HasDerivAt (deriv W) (iteratedDeriv 2 W b) b)
    (hZ : ∀ b > 0, HasDerivAt (Ztilt L q r W) (g L q r W b) b)
    (hI : ∀ b > 0, IntegrableOn
      (fun y => Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y) (Ioi b))
    (hLim : Tendsto (h L q r W) atTop (𝓝 0)) :
    ∀ b > 0, HasDerivAt (h L q r W)
      (r*Real.exp (-phi L (q+r)*b)*iteratedDeriv 2 W b) b ∧
      h L q r W b = -r*(∫ y in Ioi b, Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y) := by
  let θ := phi L (q+r)
  have hg (b : ℝ) (hb : 0 < b) :
      HasDerivAt (g L q r W) (θ*g L q r W b-r*deriv W b) b :=
    ((hZ b hb).const_mul θ).sub ((hW b hb).const_mul r)
  have hh (b : ℝ) (hb : 0 < b) :
      HasDerivAt (h L q r W) (r*Real.exp (-θ*b)*iteratedDeriv 2 W b) b := by
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-θ*y)) ((-θ)*Real.exp (-θ*b)) b := by
      simpa [id_eq,mul_comm] using (((hasDerivAt_id b).const_mul (-θ)).exp)
    have H := hexp.mul (((hdW b hb).const_mul r).sub ((hg b hb).const_mul θ))
    have HH : HasDerivAt
        (fun y : ℝ => Real.exp (-θ*y)*(r*deriv W y-θ*g L q r W y))
        (((-θ)*Real.exp (-θ*b))*(r*deriv W b-θ*g L q r W b)+
          Real.exp (-θ*b)*(r*iteratedDeriv 2 W b-θ*(θ*g L q r W b-r*deriv W b))) b := H
    have Hcancel :
        ((-θ)*Real.exp (-θ*b))*(r*deriv W b-θ*g L q r W b)+
          Real.exp (-θ*b)*(r*iteratedDeriv 2 W b-θ*(θ*g L q r W b-r*deriv W b)) =
        r*Real.exp (-θ*b)*iteratedDeriv 2 W b := by ring
    rw [Hcancel] at HH
    exact HH
  intro b hb
  refine ⟨hh b hb, ?_⟩
  have hhInt := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun y hy => hh y (hb.trans_le hy))
    (show IntegrableOn (fun y => r*Real.exp (-θ*y)*iteratedDeriv 2 W y) (Ioi b) by
      simpa only [θ, IntegrableOn, mul_assoc] using (hI b hb).const_mul r)
    hLim
  simp only [zero_sub] at hhInt
  simp only [mul_assoc, integral_const_mul] at hhInt
  linarith

