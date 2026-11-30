-- Prove2me | solution 1 for unitIAux.double_sigma_pos_of_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:08:50.735577+00:00
-- url     : https://prove2.me/submissions/9bc979fe-8711-4044-80f7-c203231499c9

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux

set_option autoImplicit true
open scoped unitInterval
open unitIAux
namespace unitIAux
theorem _root_.solution {T : I} (hT₁ : T < 1) : 0 < (2 * (1 - T) : ℝ) :=
  mul_pos two_pos (by {simp; exact hT₁})
end unitIAux
