-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.descendingRenewalSeriesBothTransformsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:39:52.646861+00:00
-- url     : https://prove2.me/submissions/c1de647c-e25a-4f18-aa02-2949ab03eb52

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Theorems.hex_8f.hex_f6.Thm_AvramDividend_Classical_geometric_renewal_explicit_powers_laplace_ac
import Theorems.hex_55.hex_d8.Thm_AvramDividend_Classical_positiveLaplace_geometric_measure_sum
import Theorems.hex_d1.hex_be.Thm_AvramDividend_Classical_positiveLaplace_lintegral_conv
import Mathlib.Tactic.FunProp

open MeasureTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (ν : Measure ℝ) (hsupp : ν (Iio 0) = 0)
    (hac : ν ≪ (volume : Measure ℝ)) (hgap : ν univ < 1) :
    ∃ β : Measure ℝ, β univ ≠ ⊤ ∧ β (Iio 0) = 0 ∧
      β.restrict (Ioi 0) ≪ (volume : Measure ℝ) ∧
      (∀ A : Set ℝ, MeasurableSet A → β A = ∑' n : ℕ, measureConvolvePow ν n A) ∧
      ∀ s : ℝ, 0 < s →
        let a := ∫⁻ z, ENNReal.ofReal (Real.exp (-s * z)) ∂ν
        (∫⁻ z, ENNReal.ofReal (Real.exp (-s * z)) ∂β) = (1 - a)⁻¹ ∧
        (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * x)) * β (Iic x)) =
          ENNReal.ofReal (1 / s) * (1 - a)⁻¹ := by
  haveI : IsFiniteMeasure ν := ⟨lt_trans hgap ENNReal.one_lt_top⟩
  obtain ⟨m, β, h0, hstep, hf, hsum, _, hfin, hs, ha, _, hc⟩ :=
    AvramDividend.Classical.geometric_renewal_explicit_powers_laplace_ac
      ν hsupp hac 1 (by simp) (by simp) hgap
  have hpow (n : ℕ) : m n = measureConvolvePow ν n := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [hstep, ih]
      rfl
  refine ⟨β, hfin, hs, ha, ?_, ?_⟩
  · intro A hA
    rw [hsum, Measure.sum_apply _ hA]
    simp [hpow]
  · intro s hspos
    let a := ∫⁻ z, ENNReal.ofReal (Real.exp (-s * z)) ∂ν
    have hp (n : ℕ) :
        (∫⁻ z, ENNReal.ofReal (Real.exp (-s * z)) ∂m n) = a ^ n := by
      induction n with
      | zero =>
        rw [h0, lintegral_dirac']
        · simp
        · fun_prop
      | succ n ih =>
        haveI : SFinite (m n) := hf n
        rw [hstep, AvramDividend.Classical.positiveLaplace_lintegral_conv, ih, pow_succ']
    constructor
    · have hm := AvramDividend.Classical.positiveLaplace_geometric_measure_sum m s a 1 hp
      rw [hsum]
      simpa only [inv_one, one_pow, one_smul, one_mul] using hm
    · simpa using hc s hspos
