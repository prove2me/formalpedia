-- Prove2me | solution 1 for Besicovitch.barC_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:28.839951+00:00
-- url     : https://prove2.me/submissions/9ee03b78-fd41-4941-9097-22b20c881fa3

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution : 0 < barC := by
  norm_num [barC]
end Besicovitch
