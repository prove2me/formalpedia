-- Prove2me | solution 1 for Erdos274.divisorClosure_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:13:30.181392+00:00
-- url     : https://prove2.me/submissions/2413b6a0-0ed9-4759-a748-f94a29325d95

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution {R T : Finset ℕ} (hRT : R ⊆ T) :
    divisorClosure R ⊆ divisorClosure T := by
  intro d hd
  obtain ⟨m, hmR, hdm⟩ := Finset.mem_biUnion.mp hd
  exact Finset.mem_biUnion.mpr ⟨m, hRT hmR, hdm⟩
end Erdos274
