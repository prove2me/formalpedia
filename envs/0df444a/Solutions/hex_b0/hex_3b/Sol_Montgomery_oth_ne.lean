-- Prove2me | solution 1 for Montgomery.oth_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:44:13.794905+00:00
-- url     : https://prove2.me/submissions/6363ae33-4a52-42c2-bd55-ba7612cd6d0d

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hr : 2 ≤ r) (i : Fin r) : oth hr i ≠ i := by
  unfold oth
  split_ifs with h
  · rw [h]
    simp [Fin.ext_iff]
  · exact Ne.symm h
end Montgomery
