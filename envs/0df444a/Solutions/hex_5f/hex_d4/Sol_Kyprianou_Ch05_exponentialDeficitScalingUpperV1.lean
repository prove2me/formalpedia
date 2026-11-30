-- Prove2me | solution 1 for Kyprianou.Ch05.exponentialDeficitScalingUpperV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:34:48.085574+00:00
-- url     : https://prove2.me/submissions/c797cc08-176d-4348-bbfd-d30bfaeae083

import Mathlib
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- The positive exponential deficit has at most linear scaling. -/
theorem solution (a y : Real) (ha : 1 ≤ a) :
    1-Real.exp (-a*y) ≤ a*(1-Real.exp (-y)) := by
  have hA : 0 < a := zero_lt_one.trans_le ha
  have hi : 0 ≤ 1-a⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ha)
  have hh := convexOn_exp.2 (Set.mem_univ (-a*y)) (Set.mem_univ (0 : Real))
    (inv_nonneg.mpr hA.le) hi (show a⁻¹+(1-a⁻¹)=1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at hh
  have he : a⁻¹*(-a*y) = -y := by field_simp [hA.ne']
  rw [he] at hh
  have h := mul_le_mul_of_nonneg_left hh hA.le
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ hA.ne',one_mul,mul_sub,mul_one,
    mul_inv_cancel₀ hA.ne'] at h
  linarith
