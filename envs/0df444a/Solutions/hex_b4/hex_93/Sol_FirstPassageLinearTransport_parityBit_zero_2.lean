-- Prove2me | solution 2 for FirstPassageLinearTransport.parityBit_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:13:51.579326+00:00
-- url     : https://prove2.me/submissions/4f2a69cd-d2e8-4dc0-91c4-047f4be07b7a

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Instances.Nat
import Definitions.hex_9e.hex_97.Def_FirstPassageLinearTransport_Basic
set_option autoImplicit true
open FirstPassageLinearTransport
theorem solution (n : ℕ) : (parityBit n 0 : ℕ) = n % 2 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
