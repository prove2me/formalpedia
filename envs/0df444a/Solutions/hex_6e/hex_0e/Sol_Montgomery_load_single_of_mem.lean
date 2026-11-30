-- Prove2me | solution 1 for Montgomery.load_single_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:14:16.299988+00:00
-- url     : https://prove2.me/submissions/c5854e87-0877-4129-97b3-cac5495122d1

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Theorems.hex_05.hex_5b.Thm_Montgomery_ind_pos
public import Theorems.hex_43.hex_67.Thm_Montgomery_ind_and
public import Theorems.hex_ce.hex_73.Thm_Montgomery_load_single


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {T : Finset V} (hT : T ∈ G.cliqueFinset r) (p q : V) :
    load r G (Pi.single T 1) p q = ind (p ∈ T) * ind (q ∈ T) := by
  rw [load_single]
  change ind (T ∈ G.cliqueFinset r ∧ p ∈ T ∧ q ∈ T) = _
  rw [ind_and, ind_and, ind_pos hT, one_mul]
end Montgomery
