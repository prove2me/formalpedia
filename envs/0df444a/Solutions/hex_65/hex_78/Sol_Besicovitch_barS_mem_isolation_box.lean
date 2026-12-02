-- Prove2me | solution 1 for Besicovitch.barS_mem_isolation_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:32.615365+00:00
-- url     : https://prove2.me/submissions/c9b0cd34-1bc6-4eec-92cf-ea7b385a729f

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
theorem _root_.solution :
    6933999999999999 / 10 ^ 16 ≤ barS ∧ barS < 6934000000000001 / 10 ^ 16 := by
  constructor <;> norm_num [barS, barC]
end Besicovitch
