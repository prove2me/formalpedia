-- Prove2me | solution 1 for Noba2018.Periodic.normalizedSmoothFitShape
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:17.792+00:00
-- url     : https://prove2.me/submissions/ddf9bef2-a494-4d7e-b07c-1f1db3c8ec33

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_86.hex_72.Thm_Noba2018_Periodic_normalizedLaplaceByParts
import Theorems.hex_5a.hex_41.Thm_Noba2018_Periodic_expWeightedTail

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hr : 0 < r) (W : ℝ → ℝ)
    (hθ : 0 < phi L (q+r))
    (hD : ∀ y > 0, HasDerivAt (iteratedDeriv 2 W) (iteratedDeriv 3 W y) y)
    (h3 : ∀ y > 0, 0 < iteratedDeriv 3 W y)
    (h2 : ∀ y > classicalBarrier W, 0 < iteratedDeriv 2 W y)
    (hI2 : ∀ b > 0, IntegrableOn
      (fun y => Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y) (Ioi b))
    (hI3 : ∀ b > 0, IntegrableOn
      (fun y => Real.exp (-phi L (q+r)*y)*iteratedDeriv 3 W y) (Ioi b))
    (hh : ∀ b > 0,
      h L q r W b = -r*(∫ y in Ioi b, Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y))
    (b : ℝ) (hb : 0 < b) :
    (phi L (q+r)/r*Real.exp (phi L (q+r)*b))*h L q r W b =
      -(iteratedDeriv 2 W b + ∫ y in Ioi b,
        Real.exp (-phi L (q+r)*(y-b))*iteratedDeriv 3 W y) := by
  let θ := phi L (q+r)
  let a := max b (classicalBarrier W)
  have ha0 : 0 < a := hb.trans_le (le_max_left _ _)
  have hm : MonotoneOn (iteratedDeriv 2 W) (Ioi a) := by
    apply (strictMonoOn_of_deriv_pos (convex_Ioi a) ?_ ?_).monotoneOn
    · intro y hy
      exact (hD y (ha0.trans hy)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioi] at hy
      have hy' : 0 < y := ha0.trans hy
      rw [(hD y hy').deriv]
      exact h3 y hy'
  have hlim0 := expWeightedTail (iteratedDeriv 2 W) θ a hθ.le
    (fun y hy => (h2 y ((le_max_right b (classicalBarrier W)).trans_lt hy)).le) hm (hI2 a ha0)
  have he (y : ℝ) : Real.exp (-θ*(y-b)) = Real.exp (θ*b)*Real.exp (-θ*y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hI2' : IntegrableOn (fun y => Real.exp (-θ*(y-b))*iteratedDeriv 2 W y) (Ioi b) := by
    simpa only [he, mul_assoc, θ, IntegrableOn] using (hI2 b hb).const_mul (Real.exp (θ*b))
  have hI3' : IntegrableOn (fun y => Real.exp (-θ*(y-b))*iteratedDeriv 3 W y) (Ioi b) := by
    simpa only [he, mul_assoc, θ, IntegrableOn] using (hI3 b hb).const_mul (Real.exp (θ*b))
  have hlim : Tendsto (fun y => Real.exp (-θ*(y-b))*iteratedDeriv 2 W y) atTop (𝓝 0) := by
    simpa only [he, mul_assoc, mul_zero] using hlim0.const_mul (Real.exp (θ*b))
  have hi := normalizedLaplaceByParts (iteratedDeriv 2 W) (iteratedDeriv 3 W) b θ
    (fun y hy => hD y (hb.trans_le hy)) hI2' hI3' hlim
  rw [← hi, hh b hb]
  simp only [he, mul_assoc, integral_const_mul]
  dsimp only [θ]
  field_simp [hr.ne']
  <;> ring

#print axioms solution
