-- Prove2me | solution 2 for PositiveRealUnitCore.div_eq_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:01:48.255614+00:00
-- url     : https://prove2.me/submissions/23d441bb-50c9-47d0-954e-13c8ce15067b

import Definitions.hex_dc.hex_4b.Def_Physlib_Units_PositiveRealUnit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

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
theorem solution (x y : U) :
    x / y = (⟨val x / val y, _root_.div_nonneg (pos x).le (pos y).le⟩ : NNReal) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
