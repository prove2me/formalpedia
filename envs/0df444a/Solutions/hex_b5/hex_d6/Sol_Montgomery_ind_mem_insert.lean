-- Prove2me | solution 1 for Montgomery.ind_mem_insert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:33:29.420391+00:00
-- url     : https://prove2.me/submissions/c762eec8-b0c1-4abb-93e1-f8550ecfa88a

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {x : V} {s : Finset V} (hx : x ∉ s) (p : V) :
    ind (p ∈ insert x s) = ind (p = x) + ind (p ∈ s) := by
  by_cases h : p = x
  · subst h
    simp [ind, hx]
  · simp [ind, h]
end Montgomery
