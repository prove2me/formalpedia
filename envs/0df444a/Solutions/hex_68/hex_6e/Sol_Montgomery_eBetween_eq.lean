-- Prove2me | solution 1 for Montgomery.eBetween_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:47:53.605111+00:00
-- url     : https://prove2.me/submissions/4f680d1a-ea1d-441c-829a-2e285ffe3c05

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
theorem _root_.solution (i j : Fin r) :
    eBetween G part i j = ∑ v ∈ P part i, ∑ u ∈ P part j, if G.Adj v u then 1 else 0 := by
  unfold eBetween
  refine sum_congr rfl fun v _ => ?_
  simp only [nbrIn, P, card_filter, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h1 : G.Adj v u <;> by_cases h2 : part u = j <;> simp [h1, h2]
end Montgomery
