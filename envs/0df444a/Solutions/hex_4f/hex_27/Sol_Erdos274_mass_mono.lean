-- Prove2me | solution 1 for Erdos274.mass_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:19:04.835863+00:00
-- url     : https://prove2.me/submissions/c47ee632-4dd9-43f1-8f4f-d1792605f832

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
theorem _root_.solution {S T : Finset ℕ} (hST : S ⊆ T) : mass S ≤ mass T := by
  exact Finset.sum_le_sum_of_subset hST
end Erdos274
