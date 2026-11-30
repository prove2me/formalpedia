-- Prove2me | solution 1 for MeasureTheory.MonotoneClass.le_def
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:20:40.040567+00:00
-- url     : https://prove2.me/submissions/ffc2440a-20bc-4d0a-ab83-c82d64e04e8c

import Definitions.hex_4f.hex_88.Def_BrownianMotion_Auxiliary_SetAlgebra_F001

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

theorem solution {C₁ C₂ : MonotoneClass α} : C₁ ≤ C₂ ↔ C₁.Has ≤ C₂.Has := Iff.rfl
