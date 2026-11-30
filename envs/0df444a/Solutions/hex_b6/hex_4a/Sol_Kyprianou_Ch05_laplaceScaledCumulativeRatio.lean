-- Prove2me | solution 1 for Kyprianou.Ch05.laplaceScaledCumulativeRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:21:44.560237+00:00
-- url     : https://prove2.me/submissions/ce486548-44ff-4e86-a426-de4560120698

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_50.hex_8b.Thm_Kyprianou_Ch05_karamataDilationLaplace
import Theorems.hex_e2.hex_93.Thm_Kyprianou_Ch05_laplaceAtOneCumulativeIntegral
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

/-- Dilate the measure, then use the rate-one cumulative identity. -/
theorem solution
    (U : Measure Real) (hs : U (Iio 0) = 0)
    (hf : ∀ a : Real, U (Icc 0 a) < ⊤)
    (x : Real) (hx : 0 < x) (hpos : 0 < (U (Icc 0 x)).toReal)
    (hi : IntegrableOn (fun y : Real =>
      Real.exp (-y)*((U (Icc 0 (x*y))).toReal/(U (Icc 0 x)).toReal)) (Ioi 0)) :
    positiveLaplace U (1/x) ≠ ⊤ ∧
    (positiveLaplace U (1/x)).toReal/(U (Icc 0 x)).toReal =
      ∫ y : Real in Ioi 0, Real.exp (-y)*((U (Icc 0 (x*y))).toReal/(U (Icc 0 x)).toReal) := by
  let c := ((U (Icc 0 x)).toReal)⁻¹
  let M := ENNReal.ofReal c • Measure.map (fun z : Real => z/x) U
  have hc : 0 < c := inv_pos.mpr hpos
  have hm : Measurable (fun z : Real => z/x) := measurable_id.div_const x
  have hM (y : Real) : M (Icc 0 y) = ENNReal.ofReal c * U (Icc 0 (x*y)) := by
    simp only [M,Measure.smul_apply,Measure.map_apply hm measurableSet_Icc]
    have he : (fun z : Real => z/x) ⁻¹' Icc 0 y = Icc 0 (x*y) := by
      ext z
      simp only [mem_preimage,mem_Icc,le_div_iff₀ hx,div_le_iff₀ hx,zero_mul]
      rw [mul_comm x y]
    rw [he,smul_eq_mul]
  have hms : M (Iio 0) = 0 := by
    simp only [M,Measure.smul_apply,Measure.map_apply hm measurableSet_Iio]
    have he : (fun z : Real => z/x) ⁻¹' Iio 0 = Iio 0 := by
      ext z
      simp [div_lt_iff₀ hx]
    rw [he,hs,smul_zero]
  have hmf (y : Real) : M (Icc 0 y) < ⊤ := by
    rw [hM]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf _)
  have he (y : Real) : (M (Icc 0 y)).toReal =
      (U (Icc 0 (x*y))).toReal/(U (Icc 0 x)).toReal := by
    rw [hM,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le]
    simp only [c,div_eq_mul_inv,mul_comm]
  have hiM : IntegrableOn (fun y : Real => Real.exp (-y)*(M (Icc 0 y)).toReal) (Ioi 0) := by
    simpa only [he] using hi
  obtain ⟨hfin,hint⟩ := laplaceAtOneCumulativeIntegral M hms hmf hiM
  have hl : positiveLaplace M 1 = ENNReal.ofReal c * positiveLaplace U (1/x) :=
    karamataDilationLaplace U x c 1 hx
  rw [hl] at hfin hint
  refine ⟨?_,?_⟩
  · intro ht
    rw [ht,ENNReal.mul_top ((ne_of_gt (ENNReal.ofReal_pos.mpr hc)))] at hfin
    exact hfin rfl
  · simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,he,c,
      div_eq_mul_inv,mul_comm] using hint
