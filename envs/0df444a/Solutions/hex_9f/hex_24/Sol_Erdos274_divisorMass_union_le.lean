-- Prove2me | solution 1 for Erdos274.divisorMass_union_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:55.695479+00:00
-- url     : https://prove2.me/submissions/90681645-4dcd-420e-9708-777aadba29b6

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Theorems.hex_d3.hex_b4.Thm_Erdos274_mass_union_le
public import Theorems.hex_ac.hex_ad.Thm_Erdos274_divisorClosure_union

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
namespace Erdos274
theorem _root_.solution (R T : Finset ℕ) :
    divisorMass (R ∪ T) ≤ divisorMass R + divisorMass T := by
  rw [divisorMass, divisorClosure_union]
  exact mass_union_le _ _
end Erdos274
