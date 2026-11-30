-- Prove2me | solution 1 for MazurTransfer.order13_actual_finite_field_picard_cardinality
-- status  : ACCEPTED   (prove)
-- author  : @Vas
-- created : 2026-10-18T07:32:48.759598+00:00
-- url     : https://prove2.me/submissions/282f2872-257e-4377-a49b-efa246447e6b

/-
Copyright (c) 2026 Vas and contributors. Released under Apache-2.0.
Literal curve: MazurTheorem WIP at 54d43d8dda8a6fcf069cc02a815f850d762c5c0c.
Generic divisor interfaces: official Anthropic FLT at
6e837e75355538c7f80bab5b956861e86c4eacc2, Apache-2.0.
Design boundary: close the unchanged existing F3/F5 arithmetic Picard
cardinality contract by specializing the accepted literal-curve theorem.
Named downstream consumer: the existing finite-field arithmetic Picard mission
and the rational Jacobian torsion reduction bound.
-/
import Theorems.hex_a6.hex_bf.Thm_MazurTransfer_order13_actual_picard_cardinality_three_or_five
import Mathlib
import Definitions.hex_dd.hex_51.Def_MazurTransfer_Order13ExplicitCurve
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_18.hex_07.Def_MazurTransfer_Order13DegreeTwoClosedPoints
import Theorems.hex_0f.hex_52.Thm_MazurTransfer_order13_actual_good_characteristic_geometry_and_finite_field_points
import Theorems.hex_41.hex_eb.Thm_MazurTransfer_order13_actual_degree_two_closed_point_counts
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_6f.hex_b6.Thm_AlgebraicCurve_exists_closedPoint_range_stalk_eq
import Theorems.hex_af.hex_8b.Thm_AlgebraicCurve_eq_of_range_stalk_eq
import Theorems.hex_61.hex_0a.Thm_AlgebraicCurve_isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one
open AlgebraicGeometry AlgebraicCurve CategoryTheory
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : IsIntegral (MazurTorsion.XOneThirteenProjectiveCurve.curveScheme (ZMod 3)) :=
  (MazurTransfer.order13_actual_good_characteristic_geometry_and_finite_field_points.1 (ZMod 3) (by decide)).1
noncomputable local instance : Algebra (ZMod 3) (MazurTorsion.XOneThirteenProjectiveCurve.curveScheme (ZMod 3)).functionField :=
  (AlgebraicCurve.baseToFunctionField (MazurTorsion.XOneThirteenProjectiveCurve.curveToBase (ZMod 3))).toAlgebra
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : IsIntegral (MazurTorsion.XOneThirteenProjectiveCurve.curveScheme (ZMod 5)) :=
  (MazurTransfer.order13_actual_good_characteristic_geometry_and_finite_field_points.1 (ZMod 5) (by decide)).1
noncomputable local instance : Algebra (ZMod 5) (MazurTorsion.XOneThirteenProjectiveCurve.curveScheme (ZMod 5)).functionField :=
  (AlgebraicCurve.baseToFunctionField (MazurTorsion.XOneThirteenProjectiveCurve.curveToBase (ZMod 5))).toAlgebra

theorem solution :
    Nat.card (AlgebraicCurve.Pic0 (ZMod 3)
      (MazurTorsion.XOneThirteenProjectiveCurve.curveScheme (ZMod 3)).functionField) = 19 ∧
    Nat.card (AlgebraicCurve.Pic0 (ZMod 5)
      (MazurTorsion.XOneThirteenProjectiveCurve.curveScheme (ZMod 5)).functionField) = 19  := by
  exact ⟨(MazurTransfer.order13_actual_picard_cardinality_three_or_five 3 (Or.inl rfl)).2,
    (MazurTransfer.order13_actual_picard_cardinality_three_or_five 5 (Or.inr rfl)).2⟩

#print axioms solution
