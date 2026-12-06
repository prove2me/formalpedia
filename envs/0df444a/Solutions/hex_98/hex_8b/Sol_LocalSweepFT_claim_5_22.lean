-- Prove2me | solution 1 for LocalSweepFT.claim_5_22
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T07:41:10.196688+00:00
-- url     : https://prove2.me/submissions/9cc10973-b589-498f-99dd-70602ad7bbb4

import Mathlib
import Definitions.hex_01.hex_33.Def_LocalSweepFT_SpaceTimeGraph

set_option autoImplicit false

namespace LS522
open LocalSweepFT

lemma hist_eq {V : Type} (G : SpaceTimeGraph V) (t : ℕ) (u : V) (hu : G.T u = t) :
    G.hist u = {x | ∃ hx : G.T x ≤ t,
      (G.A.induce {y | G.T y ≤ t}).Reachable ⟨x, hx⟩ ⟨u, hu.le⟩} := by
  subst hu; rfl

theorem main {V : Type} (G : SpaceTimeGraph V) (u₁ u₂ : V) (ht : G.T u₁ = G.T u₂) :
    G.slice u₁ = G.slice u₂ ∨ Disjoint (G.hist u₁) (G.hist u₂) := by
  set t := G.T u₁ with htdef
  have h1 := hist_eq G t u₁ rfl
  have h2 := hist_eq G t u₂ ht.symm
  set H := G.A.induce {y | G.T y ≤ t}
  by_cases hr : H.Reachable ⟨u₁, (rfl : G.T u₁ = t).le⟩ ⟨u₂, ht.symm.le⟩
  · left
    have hh : G.hist u₁ = G.hist u₂ := by
      rw [h1, h2]
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx, r⟩; exact ⟨hx, r.trans hr⟩
      · rintro ⟨hx, r⟩; exact ⟨hx, r.trans hr.symm⟩
    unfold SpaceTimeGraph.slice
    rw [hh]
  · right
    rw [Set.disjoint_left, h1, h2]
    rintro x ⟨hx, r1⟩ ⟨hx', r2⟩
    exact hr (r1.symm.trans r2)

end LS522

theorem solution {V : Type} (G : LocalSweepFT.SpaceTimeGraph V) (u₁ u₂ : V)
    (ht : G.T u₁ = G.T u₂) :
    G.slice u₁ = G.slice u₂ ∨ Disjoint (G.hist u₁) (G.hist u₂) :=
  LS522.main G u₁ u₂ ht

#print axioms solution
