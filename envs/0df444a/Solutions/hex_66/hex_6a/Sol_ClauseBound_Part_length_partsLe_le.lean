-- Prove2me | solution 1 for ClauseBound.Part.length_partsLe_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T17:46:54.869211+00:00
-- url     : https://prove2.me/submissions/b7206435-87ea-4d47-92c8-4be513835416

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Int.Star
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic
import Definitions.hex_80.hex_08.Def_PartitionStatement
import Definitions.hex_25.hex_ae.Def_ClauseBound_Part_Rec
import Definitions.hex_a2.hex_c9.Def_ClauseBound_Part_ListP
import Theorems.hex_91.hex_8e.Thm_ClauseBound_Part_partsLe_of_le
import Theorems.hex_fc.hex_d3.Thm_ClauseBound_Part_length_partsLe_mono
import Theorems.hex_60.hex_6f.Thm_ClauseBound_Part_length_partsOf

set_option autoImplicit false
section
section
open ClauseBound ClauseBound.Part
open Finset Partitions
open ListP
namespace ClauseBound.Part
theorem _root_.solution (E k : ℕ) : (partsLe E k).length ≤ Partitions.p E := by
  rw [← length_partsOf, ← partsLe_of_le (le_max_right k E)]
  exact length_partsLe_mono E (le_max_left k E)
end ClauseBound.Part
