-- Prove2me | solution 1 for Montgomery.cl_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:08:37.493015+00:00
-- url     : https://prove2.me/submissions/637e4cbd-86aa-4dbd-8db6-1f204714362a

module
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Theorems.hex_34.hex_53.Thm_Montgomery_image_part_eq_univ


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hG : IsPartite G part) : cl G part univ = G.cliqueFinset r := by
  unfold cl
  rw [card_univ, Fintype.card_fin]
  exact filter_true_of_mem fun t ht => image_part_eq_univ hG ht
end Montgomery
