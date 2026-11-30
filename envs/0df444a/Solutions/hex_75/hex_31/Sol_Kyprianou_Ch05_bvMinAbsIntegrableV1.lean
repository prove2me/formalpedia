-- Prove2me | solution 1 for Kyprianou.Ch05.bvMinAbsIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:42:57.832366+00:00
-- url     : https://prove2.me/submissions/17202694-3576-4557-8966-4f796a472324

import Mathlib
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Theorems.hex_6f.hex_d9.Thm_ProbabilityTheory_IsLevyMeasure_lintegral_min_one_sq_lt_top
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Integrability of the bounded variation Lévy truncation. -/
theorem solution
    (ν : Measure ℝ) (hν : IsLevyMeasure ν)
    (hsmall : (∫⁻ y in Ioo (-1 : ℝ) 1,
      ENNReal.ofReal |y| ∂ν) < ⊤) :
    Integrable (fun x : ℝ => min (1 : ℝ) |x|) ν := by
  have hs : Integrable (fun x : ℝ => |x|) (ν.restrict (Ioo (-1 : ℝ) 1)) := by
    refine ⟨by fun_prop, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x => abs_nonneg x)).2 hsmall
  have hi : Integrable (Set.indicator (Ioo (-1 : ℝ) 1) fun x => |x|) ν := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact hs
  have hl : Integrable (fun x : ℝ => min 1 (x ^ 2)) ν := by
    refine ⟨by fun_prop, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x => le_min zero_le_one (sq_nonneg x))).2
        (IsLevyMeasure.lintegral_min_one_sq_lt_top hν)
  apply (hi.add hl).mono' (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg x))]
  change min 1 |x| ≤ (Ioo (-1 : ℝ) 1).indicator (fun x => |x|) x + min 1 (x ^ 2)
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hx]
    exact (min_le_right 1 |x|).trans
      (le_add_of_nonneg_right (le_min zero_le_one (sq_nonneg x)))
  · rw [Set.indicator_of_notMem hx, zero_add]
    have hx' : 1 ≤ |x| := by
      by_contra hn
      exact hx (abs_lt.mp (lt_of_not_ge hn))
    have hsq : 1 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    rw [min_eq_left hx', min_eq_left hsq]

