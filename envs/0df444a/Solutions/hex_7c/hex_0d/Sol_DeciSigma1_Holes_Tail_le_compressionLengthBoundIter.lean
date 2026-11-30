-- Prove2me | solution 1 for DeciSigma1.Holes.Tail.le_compressionLengthBoundIter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T15:05:15.300974+00:00
-- url     : https://prove2.me/submissions/fbec4386-8d4b-45b9-9642-358bdc67e5b9

module
public import Definitions.hex_6d.hex_8f.Def_LeanPool_DeciSigma1_Holes_Periodic_Bound
public import Definitions.hex_2f.hex_98.Def_LeanPool_DeciSigma1_Holes_Periodic_Transport
public import Definitions.hex_e9.hex_09.Def_LeanPool_DeciSigma1_Holes_Tail_RunCovers
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Definitions.hex_0e.hex_0b.Def_LeanPool_DeciSigma1_Holes_Tail_Compression
public import Theorems.hex_20.hex_ee.Thm_DeciSigma1_Readers_Dominates_trans
public import Theorems.hex_25.hex_6e.Thm_DeciSigma1_Readers_FreshDominates_trans
public import Theorems.hex_3a.hex_85.Thm_DeciSigma1_Words_IsConjugate_trans


set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Tail
open DeciSigma1.Holes.Periodic DeciSigma1.Readers DeciSigma1.Words
variable {α S : Type} {k : ℕ}
namespace DeciSigma1.Holes.Tail
theorem _root_.solution (k N D : ℕ) : ∀ n E, E ≤ compressionLengthBoundIter k N D n E
  | 0, _ => le_rfl
  | n + 1, E => (Nat.le_add_right E _).trans (solution k N D n _)
end DeciSigma1.Holes.Tail
