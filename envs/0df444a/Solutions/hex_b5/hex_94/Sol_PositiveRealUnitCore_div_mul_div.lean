-- Prove2me | solution 1 for PositiveRealUnitCore.div_mul_div
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:57:19.919476+00:00
-- url     : https://prove2.me/submissions/c5ac402c-4e86-44b8-8645-788806801b0a

import Definitions.hex_dc.hex_4b.Def_Physlib_Units_PositiveRealUnit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Theorems.hex_7e.hex_0e.Thm_PositiveRealUnitCore_val_ne_zero



/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Copyright (c) 2026 Hirotaka Monya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Hirotaka Monya
-/

/-!
# A. Shared arithmetic for positive-real unit types

`PositiveRealUnitCore` records a unit magnitude and its inverse construction.
Each concrete unit declares this instance explicitly and keeps its own structure.
The inhabited and same-type division instances, rescaling operation, and arithmetic
laws are provided generically. No command or type-specific lemma wrappers are needed.

The arithmetic is adapted from the existing unit modules by Joseph Tooby-Smith.
This interface describes an individual unit type, independently of the selection
and combination of units by `UnitMagnitudeCatalog` and `UnitSystem`.
-/

open NNReal

/-!
## A.1. Representation and instances
-/

open PositiveRealUnitCore

variable {U : Type} [PositiveRealUnitCore U]

/-!
## A.2. Unit ratios
-/

theorem solution (x y z : U) : (x / y : NNReal) * (y / z) = x / z := by
  apply NNReal.eq
  change val x / val y * (val y / val z) = val x / val z
  rw [div_mul_div_comm, mul_comm (val x) (val y),
    mul_div_mul_left _ _ (val_ne_zero y)]
