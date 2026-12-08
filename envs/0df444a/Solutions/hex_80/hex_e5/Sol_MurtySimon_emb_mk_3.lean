-- Prove2me | solution 3 for MurtySimon.emb_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:02:54.901898+00:00
-- url     : https://prove2.me/submissions/959a8639-7772-4389-a2ac-547da03a2555

module
public import Definitions.hex_c3.hex_b5.Def_MurtySimon_Bound
public import Definitions.hex_ae.hex_93.Def_MurtySimon_Equality
set_option autoImplicit true
@[expose] public section
public section
open MurtySimon
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
noncomputable section
theorem solution (M : Finset (Sym2 V)) (v : Sym2 V) :
    emb G M ((aux G M).connectedComponentMk v) = (aux G ∅).connectedComponentMk v := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold emb; try unfold aux; try unfold connectedComponentMk; first | rfl | ring | abel | norm_num | simp_all | grind)
