-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.network_congestion_cls_complete
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:44:48.240417+00:00
-- url     : https://prove2.me/submissions/fe4e738a-e7f4-4d93-8b8b-983ea35d2db8

import Theorems.hex_22.hex_60.Thm_NetworkEquilibriumCLS_LinearNash_network_cls_membership
import Theorems.hex_5b.hex_ee.Thm_NetworkEquilibriumCLS_LinearNash_dag_cls_hard
import Theorems.hex_39.hex_44.Thm_NetworkEquilibriumCLS_LinearNash_dag_to_network
import Theorems.hex_f1.hex_a0.Thm_NetworkEquilibriumCLS_LinearNash_dag_checkable
import Theorems.hex_62.hex_d4.Thm_NetworkEquilibriumCLS_LinearNash_clsHard_trans
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans

open NetworkEquilibriumCLS.LinearNash

theorem solution :
    ∃ k : ℕ, InCLS (bounded networkSearch k) ∧
    InCLS (bounded dagSearch k) ∧ CLSHard (bounded dagSearch k) ∧
    CLSHard (bounded networkSearch k) := by
  obtain ⟨k, hmem⟩ := network_cls_membership
  have hdagHard : CLSHard (bounded dagSearch k) := by
    intro R hR
    obtain ⟨f, g, hf, hg, hfg⟩ := dag_cls_hard R hR
    refine ⟨f, g, hf, hg, fun s hs => ⟨(hfg s hs).1, fun t ht => (hfg s hs).2 t ht.1⟩⟩
  refine ⟨k, hmem, ⟨⟨?_, ?_, dag_checkable k⟩,
    ConstrSOSP.searchReduces_trans _ _ _ (dag_to_network k) hmem.2⟩, hdagHard,
    clsHard_trans hdagHard (dag_to_network k)⟩
  · intro x hx
    obtain ⟨G, hG, -, -, rfl⟩ := hx
    exact hmem.1.1 _ ⟨G, hG, rfl⟩
  · exact ⟨k, fun x y _ hy => hy.2⟩
