-- Prove2me | solution 2 for ErdosRubinTaylor.ncard_eq_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:06:34.16425+00:00
-- url     : https://prove2.me/submissions/16d94fd9-72d0-409f-ac56-557b10f26101

module
public import Definitions.hex_e3.hex_2f.Def_ChoosabilityLib_ERTBasic
public import Definitions.hex_6c.hex_53.Def_ChoosabilityLib_ERTGallai

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*} {G : SimpleGraph V}
variable [Fintype V]
omit [Fintype V]
namespace ErdosRubinTaylor
theorem _root_.solution [Finite V] {T : Set V} {n : ℕ} (e : G.induce T ≃g cycleGraph n) :
    T.ncard = n := by
  classical
  have := Fintype.ofFinite V
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, Fintype.card_congr e.toEquiv,
    Fintype.card_fin]
end ErdosRubinTaylor
