-- Prove2me | solution 1 for Nock.Verb.editOk_next
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T12:21:57.669401+00:00
-- url     : https://prove2.me/submissions/29cc76d3-fa97-429b-bfe1-8c9943464f4f

module
public import Definitions.hex_69.hex_bb.Def_LeanPool_PureNock_Verb
public import Definitions.hex_23.hex_be.Def_LeanPool_PureNock_Semantics
public import Definitions.hex_fe.hex_1a.Def_LeanPool_PureNock_Agreement
public import Theorems.hex_ea.hex_5b.Thm_Nock_Verb_editOk_reduce
public import Theorems.hex_a9.hex_93.Thm_Nock_Verb_editOk_replaceAux
public import Theorems.hex_6a.hex_d5.Thm_Nock_Verb_editOk_enum
public import Theorems.hex_11.hex_41.Thm_Nock_Verb_mem_nodes_of_map
public import Theorems.hex_68.hex_cc.Thm_Nock_Verb_next_eq_some_iff


set_option autoImplicit true
@[expose] public section
public section
open Nock
open Nock.Verb
open Noun
namespace Nock.Verb
theorem _root_.solution {v v'} (h : next v = some v') (hok : editOk v = true) : editOk v' = true := by
  obtain ⟨i, sub, r₀, hmax, hmap, hdom, hred, hv'⟩ := next_eq_some_iff.1 h
  have hoksub : editOk sub = true := editOk_enum v 0 hok (i, sub) (mem_nodes_of_map hmap)
  have hokr0 : editOk r₀ = true := editOk_reduce hred hoksub
  obtain ⟨w, hmapw, hpw⟩ := hmax.1
  have hpsub : Verb.isPending sub = true := (Option.some.inj (hmapw.symm.trans hmap)) ▸ hpw
  rw [hv', replaceAt]
  apply editOk_replaceAux i r₀ hokr0 v 0 hok
  intro s hs
  have hms : map i v = some s := hs
  exact (Option.some.inj (hms.symm.trans hmap)) ▸ hpsub
end Nock.Verb
