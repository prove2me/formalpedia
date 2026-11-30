-- Prove2me | solution 1 for Fraction.lt_one_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:08:33.502462+00:00
-- url     : https://prove2.me/submissions/fe47b6d9-ab28-4c61-adb2-2a721339afda

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction

set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction
namespace Fraction
theorem _root_.solution {n i : ℕ} (hi : 0 ≤ i) (hn : i < n) : Fraction (lt_of_le_of_lt hi hn) (le_of_lt hn) < 1 :=
  Subtype.coe_lt_coe.mp ((div_lt_one (Nat.cast_pos.mpr (lt_of_le_of_lt hi hn))).mpr (Nat.cast_lt.mpr hn))
end Fraction
