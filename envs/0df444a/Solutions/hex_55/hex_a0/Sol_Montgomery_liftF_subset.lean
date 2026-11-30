-- Prove2me | solution 1 for Montgomery.liftF_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:18:01.938532+00:00
-- url     : https://prove2.me/submissions/5684fda9-709d-428e-a30d-f50fb3b47068

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Theorems.hex_ce.hex_88.Thm_Montgomery_mem_liftF

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
variable (U : Finset V)
variable {U}
namespace Montgomery
theorem _root_.solution (T : Finset {x // x ∈ U}) : liftF U T ⊆ U := fun x hx =>
  (mem_liftF.1 hx).1
end Montgomery
