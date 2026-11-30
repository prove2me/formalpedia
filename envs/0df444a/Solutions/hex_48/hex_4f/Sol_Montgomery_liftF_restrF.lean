-- Prove2me | solution 1 for Montgomery.liftF_restrF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:06:36.425583+00:00
-- url     : https://prove2.me/submissions/c1b8edc5-a264-4e74-b4ea-57fdfe79c760

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Theorems.hex_ce.hex_88.Thm_Montgomery_mem_liftF
public import Theorems.hex_ce.hex_7b.Thm_Montgomery_mem_restrF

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
theorem _root_.solution {T : Finset V} (hT : T ⊆ U) : liftF U (restrF U T) = T := by
  ext x
  rw [mem_liftF]
  constructor
  · rintro ⟨_, h⟩
    exact mem_restrF.1 h
  · intro h
    exact ⟨hT h, mem_restrF.2 h⟩
end Montgomery
