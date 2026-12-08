-- Prove2me | solution 2 for MurtySimon.emb_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:51:37.81206+00:00
-- url     : https://prove2.me/submissions/2ae9c348-1766-4308-aa28-82f0c1ff93ba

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
  first | rfl | exact Iff.rfl | (ext; rfl)
