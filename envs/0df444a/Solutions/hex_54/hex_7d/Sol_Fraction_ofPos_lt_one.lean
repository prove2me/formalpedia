-- Prove2me | solution 1 for Fraction.ofPos_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:09:40.037257+00:00
-- url     : https://prove2.me/submissions/11a192df-8acf-4ebd-8451-74a2e3eb2a79

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Theorems.hex_b2.hex_f9.Thm_Fraction_lt_one_of_lt

set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction
namespace Fraction
theorem _root_.solution {n : ℕ} (hn : 1 < n) : ofPos (lt_trans zero_lt_one hn) < 1 := lt_one_of_lt zero_le_one hn
end Fraction
