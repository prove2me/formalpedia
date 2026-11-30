-- Prove2me | solution 1 for RealIntervals.ordconn_of_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:32:08.291363+00:00
-- url     : https://prove2.me/submissions/6dbe8886-aace-46b9-b3cf-d70bfb58e7e3

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals

set_option autoImplicit true
open Set
open RealIntervals
namespace RealIntervals
theorem _root_.solution {X : Set ℝ} (conn : IsConnected X)
    (a : ℝ) (aX : a ∈ X) (b : ℝ) (bX : b ∈ X) : Icc a b ⊆ X := by
  have : OrdConnected X :=
    IsPreconnected.ordConnected (IsConnected.isPreconnected conn)
  exact Set.Icc_subset X aX bX
end RealIntervals
