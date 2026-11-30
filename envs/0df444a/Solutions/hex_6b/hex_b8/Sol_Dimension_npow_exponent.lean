-- Prove2me | solution 1 for Dimension.npow_exponent
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:50:21.221129+00:00
-- url     : https://prove2.me/submissions/d575fa18-8f9e-4dea-983b-8b814806480e

import Definitions.hex_65.hex_46.Def_Physlib_Units_Dimension
import Definitions.hex_41.hex_66.Def_Physlib_Units_Exponent
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Algebra.Order.Ring.Rat



/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!

# Dimension

In this module we define the type `Dimension` which carries the dimension
of a physical quantity.

A `Dimension B` is parameterised by a *basis* `B` of base dimensions equipped with a
`DimensionBasis` representation. Each representation is additively equivalent to assigning an
`Exponent` to every base dimension `b : B`. The parameterisation is purely in
the dimensional *algebra*: `Dimension B` is a `CommGroup` for every represented basis `B`
(multiplication adds exponents, inversion negates them), so quantities can be typed by
dimensions over any basis. The commutative-group, `Exponent`- and `ℚ`-power structures, decidable
equality (`DecidableEq`), the base vectors `single b`, and the change-of-basis map
`extend` are all generic in `B`.

PhysLib's default basis is `LTMCTDimensionBase` — length, time, mass, charge,
temperature — whose projections and named generators (`L𝓭`, `T𝓭`, …) live in
`Physlib.Units.LTMCTDimensionBase`. It is *charge*-based with five generators, so it
is **not** the SI/ISQ base-quantity set; the ISQ set is `ISQDimensionBase`, and other
systems (Gaussian–CGS, natural units, …) are equally expressible as `Dimension B` for
a suitable basis `B`.

-/

/-!

## Defining dimensions

-/

open Dimension

variable {B : Type} [DimensionBasis B]

theorem solution (d : Dimension B) (n : ℕ) (b : B) :
    (d ^ n).exponent b = n • d.exponent b := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_exponent_definition_proof, ih, succ_nsmul]
