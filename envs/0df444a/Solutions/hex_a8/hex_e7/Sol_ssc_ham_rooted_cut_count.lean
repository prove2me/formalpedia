-- Prove2me | solution 1 for ssc_ham_rooted_cut_count
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:49.367411+00:00
-- url     : https://prove2.me/submissions/644a8038-4cb7-4db1-a2f8-306d42205e1d

import Definitions.hex_b9.hex_7c.Def_SscHamCuts

open Ssc Ssc.HamCuts

private noncomputable def freeCut {V : Type*} (root : V) : RootedCut root ≃ ({v : V // v ≠ root} → Bool) := by
  classical
  exact {
    toFun := fun f v => f.val v.val
    invFun := fun g => ⟨fun v => if h : v = root then false else g ⟨v,h⟩, by simp⟩
    left_inv := fun f => Subtype.ext (funext (fun v => by
      by_cases h : v = root
      · subst v; simp [f.property]
      · simp [h]))
    right_inv := fun g => funext (fun v => by simp [v.property]) }

theorem solution {V : Type*} [Fintype V] (root : V) [Fintype (RootedCut root)] :
    Fintype.card (RootedCut root)=2^(Fintype.card V-1) := by
  classical
  rw [Fintype.card_congr (freeCut root),Fintype.card_fun,Fintype.card_bool]
  congr 1
  simp
