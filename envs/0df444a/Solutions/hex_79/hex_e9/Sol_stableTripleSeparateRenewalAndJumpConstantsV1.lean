-- Prove2me | solution 1 for stableTripleSeparateRenewalAndJumpConstantsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:13:05.354919+00:00
-- url     : https://prove2.me/submissions/7d8b1eb3-159e-45f3-9677-864485f8eb40

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (x a b α C D J : ℝ) (hC : 0 < C) (hD : 0 < D) (hJ : 0 < J)
    (Au Av Ay : Set ℝ) (hu : MeasurableSet Au) (hv : MeasurableSet Av) (hy : MeasurableSet Ay) :
    (∫⁻ y : ℝ in Ay ∩ Icc 0 x,
      (∫⁻ v : ℝ in Av ∩ Ici y,
        (∫⁻ u : ℝ in Au ∩ Ioi 0,
          ENNReal.ofReal (C*(x-y)^(a-1)) * ENNReal.ofReal (D*(v-y)^(b-1)) *
            ENNReal.ofReal (J*(u+v)^(-α-1)) ∂volume) ∂volume) ∂volume)
    = ENNReal.ofReal (C*D*J) *
      (∫⁻ y : ℝ in Ay ∩ Icc 0 x,
        (∫⁻ v : ℝ in Av ∩ Ici y,
          (∫⁻ u : ℝ in Au ∩ Ioi 0,
            ENNReal.ofReal ((x-y)^(a-1)*(v-y)^(b-1)/((v+u)^(1+α))) ∂volume) ∂volume) ∂volume) := by
  let k (y v u : ℝ) := ENNReal.ofReal ((x-y)^(a-1)*(v-y)^(b-1)/((v+u)^(1+α)))
  let c : ENNReal := ENNReal.ofReal (C*D*J)
  have hcTop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  change _ = c * (∫⁻ y : ℝ in Ay ∩ Icc 0 x,
    (∫⁻ v : ℝ in Av ∩ Ici y,
      (∫⁻ u : ℝ in Au ∩ Ioi 0, k y v u ∂volume) ∂volume) ∂volume)
  have hmove : (∫⁻ y : ℝ in Ay ∩ Icc 0 x,
      (∫⁻ v : ℝ in Av ∩ Ici y,
        (∫⁻ u : ℝ in Au ∩ Ioi 0, c * k y v u ∂volume) ∂volume) ∂volume)
      = c * (∫⁻ y : ℝ in Ay ∩ Icc 0 x,
      (∫⁻ v : ℝ in Av ∩ Ici y,
        (∫⁻ u : ℝ in Au ∩ Ioi 0, k y v u ∂volume) ∂volume) ∂volume) := by
    simp_rw [lintegral_const_mul' _ _ hcTop]
  rw [← hmove]
  apply setLIntegral_congr_fun (hy.inter measurableSet_Icc)
  intro y yy
  apply setLIntegral_congr_fun (hv.inter measurableSet_Ici)
  intro v vv
  apply setLIntegral_congr_fun (hu.inter measurableSet_Ioi)
  intro u uu
  have hy' : 0 ≤ y := yy.2.1
  have hvy : 0 ≤ v-y := sub_nonneg.mpr vv.2
  have hxy : 0 ≤ x-y := sub_nonneg.mpr yy.2.2
  have huv : 0 ≤ u+v := add_nonneg uu.2.le (hy'.trans vv.2)
  have hp : 0 ≤ C*(x-y)^(a-1) := mul_nonneg hC.le (Real.rpow_nonneg hxy _)
  have hq : 0 ≤ D*(v-y)^(b-1) := mul_nonneg hD.le (Real.rpow_nonneg hvy _)
  change ENNReal.ofReal (C*(x-y)^(a-1)) * ENNReal.ofReal (D*(v-y)^(b-1)) *
      ENNReal.ofReal (J*(u+v)^(-α-1)) = c*k y v u
  rw [← ENNReal.ofReal_mul hp,← ENNReal.ofReal_mul (mul_nonneg hp hq)]
  change ENNReal.ofReal (C*(x-y)^(a-1)*(D*(v-y)^(b-1))*(J*(u+v)^(-α-1))) =
    ENNReal.ofReal (C*D*J)*k y v u
  rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC.le hD.le) hJ.le)]
  congr 1
  rw [show -α-1 = -(1+α) by ring,Real.rpow_neg huv,div_eq_mul_inv,add_comm u v]
  ring
