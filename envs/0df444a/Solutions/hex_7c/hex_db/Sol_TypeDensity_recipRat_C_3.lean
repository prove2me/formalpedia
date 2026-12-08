-- Prove2me | solution 3 for TypeDensity.recipRat_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:12.372937+00:00
-- url     : https://prove2.me/submissions/7f4967dd-50c0-4ddb-bc7e-77da5256da4d

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_e5.hex_23.Def_TypeDensity_Reciprocity_Defs
import Theorems.hex_e0.hex_b6.Thm_TypeDensity_recipRat_algebraMap
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Log
set_option autoImplicit false

open TypeDensity
theorem solution (r : ℚ) : recipRat (RatFunc.C r) = RatFunc.C r := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold recipRat; try unfold RatFunc.C; first | rfl | ring | abel | norm_num | simp_all | grind)
