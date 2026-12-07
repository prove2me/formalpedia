-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.weighted_laplace_second_difference_mass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:50:59.921603+00:00
-- url     : https://prove2.me/submissions/e0e573a0-ba89-45ea-806d-edc3c7c2353f

import Theorems.hex_b2.hex_c7.Thm_Kyprianou_Ch10_Grey_weighted_integral_of_compensated_laplace_kernel
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    (μ : Measure Mass) [IsFiniteMeasure μ] (c : Mass) (hc : c ≠ ⊤) :
    let E := fun (a : Time) (z : Mass) => (expNegMass a z).toReal
    let W := fun z : Mass => Real.toNNReal ((E 0 z - E 1 z)^2)
    let L := fun a : Time => ∫ z, E a z ∂μ
    let ν := c • μ.withDensity (fun w => (W w : Mass))
    ν univ < ⊤ ∧ ν.real univ = c.toReal * (L 2 - 2*L 1 + L 0) := by
  dsimp only
  let E := fun (a : Time) (z : Mass) => (expNegMass a z).toReal
  let W := fun z : Mass => Real.toNNReal ((E 0 z - E 1 z)^2)
  let L := fun a : Time => ∫ z, E a z ∂μ
  let ν := c • μ.withDensity (fun w => (W w : Mass))
  change ν univ < ⊤ ∧ ν.real univ = c.toReal * (L 2 - 2*L 1 + L 0)
  have hB (a : Time) (z : Mass) : E a z ≤ 1 := by
    unfold E expNegMass
    split
    · simp
    · rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg a.coe_nonneg ENNReal.toReal_nonneg)
  have hW (z : Mass) : (W z : Mass) ≤ 1 := by
    rw [← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_one,
      Real.coe_toNNReal _ (sq_nonneg _)]
    have hb (a : Time) : 0 ≤ E a z := ENNReal.toReal_nonneg
    exact (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨by linarith [hb 0,hB 1 z],by linarith [hb 1,hB 0 z]⟩)
  have hf : ν univ < ⊤ := by
    change c * (μ.withDensity fun w => (W w : Mass)) univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ]
    refine ENNReal.mul_lt_top hc.lt_top (lt_of_le_of_lt (lintegral_mono hW) ?_)
    simpa using measure_lt_top μ univ
  refine ⟨hf,?_⟩
  let G := fun z : Mass =>
      if z = 0 then ((2:Time):ℝ)*(((2:Time):ℝ)-1)/2 else if z = ⊤ then ((2:Time):ℝ)-1 else
        (Real.exp (-(((2:Time):ℝ)*z.toReal)) - 1 + ((2:Time):ℝ)*(1-Real.exp (-z.toReal))) /
          (1-Real.exp (-z.toReal))^2
  have hG : G = fun _ => (1:ℝ) := by
    funext z
    by_cases hz : z = 0
    · norm_num [G,hz]
    by_cases hz' : z = ⊤
    · norm_num [G,hz,hz']
    have hpos : 0 < z.toReal := ENNReal.toReal_pos hz hz'
    have hN : 1 - Real.exp (-z.toReal) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hpos)).ne'
    norm_num [G,hz,hz']
    rw [show -(2*z.toReal) = -z.toReal + -z.toReal by ring, Real.exp_add]
    field_simp [hN] <;> ring
  have hh := Kyprianou.Ch10.Grey.weighted_integral_of_compensated_laplace_kernel μ c 2
  change (∫ z, G z ∂ν) = c.toReal * (L 2 - L 0 + ((2:Time):ℝ)*(L 0 - L 1)) at hh
  rw [hG, integral_const, smul_eq_mul, mul_one] at hh
  rw [hh]
  rw [show (((2:Time):ℝ)) = 2 by norm_num]
  ring
