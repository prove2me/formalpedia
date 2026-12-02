-- Prove2me | solution 1 for Besicovitch.RationalInterval.singleton_contains
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:13:50.569462+00:00
-- url     : https://prove2.me/submissions/69b354e4-a5cc-47f0-958f-8eff9c0037f7

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval

set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
open Besicovitch.RationalInterval
namespace Besicovitch.RationalInterval
theorem _root_.solution (q : ℚ) : (singleton q).Contains q := by
  simp [Contains, singleton]
end Besicovitch.RationalInterval
