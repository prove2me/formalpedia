-- Prove2me | solution 1 for MacMahon.winner_universal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:38:40.371864+00:00
-- url     : https://prove2.me/submissions/27d7b155-5a31-4067-9622-dd040b24e743

module
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_04.hex_94.Def_MacMahon_WitnessData
public import Definitions.hex_5b.hex_40.Def_MacMahon_Witness
public import Theorems.hex_dd.hex_4d.Thm_MacMahon_witness_facts

set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon
namespace MacMahon
theorem _root_.solution (b : Fin 10) : Universal (winner b) := by
  intro i j hij
  obtain ⟨hinj,hfit⟩ := witness_facts b i j hij
  let f : Slot → Stock (winner b) := fun k =>
    ⟨witness b i j k, ⟨0, by rw [(hfit k).1]; decide⟩⟩
  refine ⟨⟨f, ?_⟩, fun k => (hfit k).2⟩
  intro k l heq
  exact hinj (congrArg Sigma.fst heq)
end MacMahon
