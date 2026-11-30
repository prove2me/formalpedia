-- Prove2me | solution 1 for Montgomery.total_single_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:15:33.601848+00:00
-- url     : https://prove2.me/submissions/3805fbf6-09cf-418c-ab08-628238e8862a

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Theorems.hex_9c.hex_11.Thm_Montgomery_total_single


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {T : Finset V} (hT : T ∈ G.cliqueFinset r) :
    total r G (Pi.single T 1) = 1 := by
  rw [total_single, if_pos hT]
end Montgomery
