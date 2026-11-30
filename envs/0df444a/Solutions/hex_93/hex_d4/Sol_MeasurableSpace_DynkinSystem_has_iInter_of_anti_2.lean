-- Prove2me | solution 2 for MeasurableSpace.DynkinSystem.has_iInter_of_anti
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T17:51:03.043878+00:00
-- url     : https://prove2.me/submissions/fe566252-f909-44cd-9ad5-d4a0efeb5a4b

import Mathlib
import Definitions.hex_3e.hex_5f.Def_SourceProof_725d415b1889abc367581e81

import Definitions.hex_ff.hex_f8.Def_BrownianMotion_Auxiliary_SetAlgebra_F000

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



-- TODO: put this in Mathlib.MeasureTheory.PiSystem perhaps, just after
-- `MeasurableSpace.DynkinSystem.has_diff`

variable {α : Type*} (d : DynkinSystem α)

theorem solution {α : Type*} (d : DynkinSystem α)
    {B : ℕ → Set α} (h_anti : Antitone B) (hB : ∀ (i : ℕ), d.Has (B i)) : d.Has (⋂ i, B i) := by
  first
  | exact Prove2MeSourceProof.h_725d415b1889abc367581e81
  | apply Prove2MeSourceProof.h_725d415b1889abc367581e81 <;> assumption

