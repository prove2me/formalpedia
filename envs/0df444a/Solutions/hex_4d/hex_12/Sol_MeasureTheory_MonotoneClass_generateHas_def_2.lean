-- Prove2me | solution 2 for MeasureTheory.MonotoneClass.generateHas_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:52:03.558037+00:00
-- url     : https://prove2.me/submissions/e1934896-d00d-4de8-bae4-79e804ad7818

import Definitions.hex_ba.hex_89.Def_BrownianMotion_Auxiliary_SetAlgebra_F005

/-
Copyright (c) 2024 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/


open MeasurableSpace Set

open MeasureTheory

variable {α : Type*}

/-
This file is ready to be upstreamed to Mathlilb almost as it is, just move the PiSystem section to
the Mathlib.MeasureTheory.PiSystem file, the rest can be put at the end of
Mathlib.MeasureTheory.SetAlgebra as it is.
Remember to update the docstrings of the Mathlib files accordingly.
-/

open MeasureTheory.MonotoneClass

variable (C : MonotoneClass α)

section PiSystem

-- TODO: put this in Mathlib.MeasureTheory.PiSystem perhaps, just after
-- `MeasurableSpace.DynkinSystem.has_diff`

variable {α : Type*} (d : DynkinSystem α)

end PiSystem



variable {s : Set (Set α)}
theorem solution : (generate s).Has = GenerateHas s := by 
  rfl
