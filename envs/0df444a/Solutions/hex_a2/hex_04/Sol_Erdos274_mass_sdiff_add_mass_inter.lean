-- Prove2me | solution 1 for Erdos274.mass_sdiff_add_mass_inter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:30.711279+00:00
-- url     : https://prove2.me/submissions/e2862b27-187d-4e24-9c23-b7b5148b7283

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
theorem _root_.solution (S T : Finset ℕ) :
    mass (S \ T) + mass (S ∩ T) = mass S := by
  classical
  rw [mass, mass, mass, ← Finset.sum_union (Finset.disjoint_sdiff_inter S T),
    Finset.sdiff_union_inter]
end Erdos274
