-- Prove2me | solution 1 for Besicovitch.Example.clm_norm_le_abs_apply_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:08:39.474155+00:00
-- url     : https://prove2.me/submissions/036d5e7c-a92e-4f77-9735-5d5f4153cb50

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
public import Theorems.hex_db.hex_17.Thm_Besicovitch_Example_clm_apply_eq_mul

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (A : ℝ →L[ℝ] ℝ) : ‖A‖ ≤ |A 1| :=
  A.opNorm_le_bound (abs_nonneg _) fun z ↦ by
    rw [clm_apply_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
end Besicovitch.Example
