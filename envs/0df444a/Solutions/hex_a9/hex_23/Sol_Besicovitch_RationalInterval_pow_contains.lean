-- Prove2me | solution 1 for Besicovitch.RationalInterval.pow_contains
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:24:01.088495+00:00
-- url     : https://prove2.me/submissions/730f1d1c-4857-4a78-8995-41b2b061eb74

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval
public import Theorems.hex_67.hex_90.Thm_Besicovitch_RationalInterval_singleton_contains
public import Theorems.hex_17.hex_c3.Thm_Besicovitch_RationalInterval_mul_contains

set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
open Besicovitch.RationalInterval
namespace Besicovitch.RationalInterval
theorem _root_.solution {I : RationalInterval} {x : ℝ} (hx : I.Contains x) :
    ∀ n, (I.pow n).Contains (x ^ n)
  | 0 => by simpa [pow] using singleton_contains 1
  | n + 1 => by
      simpa [pow, pow_succ] using mul_contains (solution hx n) hx
end Besicovitch.RationalInterval
