-- Prove2me | solution 1 for Erdos274.divisorMass_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:28.514454+00:00
-- url     : https://prove2.me/submissions/c19bc4cb-cc49-4bbd-89fa-101804230ec7

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Theorems.hex_a7.hex_0b.Thm_Erdos274_divisorClosure_mono
public import Theorems.hex_4f.hex_27.Thm_Erdos274_mass_mono

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution {R T : Finset ℕ} (hRT : R ⊆ T) :
    divisorMass R ≤ divisorMass T :=
  mass_mono (divisorClosure_mono hRT)
end Erdos274
