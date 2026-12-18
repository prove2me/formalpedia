-- Prove2me | solution 1 for KidneyCore.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:13:40.219124+00:00
-- url     : https://prove2.me/submissions/8004c391-d727-4a45-936a-4d1c5ed22d0a

import Theorems.hex_af.hex_75.Thm_KidneyCore_theorem_2
import Theorems.hex_19.hex_a9.Thm_KidneyCore_lemma_10

open KidneyCore

/-- On a finite vertex set the independent odd-cycle number exists. -/
theorem KidneyCoreAux.exists_oddCycleNumber {V : Type*} [Fintype V] (G : CompatibilityGraph V) :
    ∃ ν, IsIndependentOddCycleNumber G ν := by
  classical
  have hbound : ∀ F : IndependentOddCycleFamily G, F.count ≤ Fintype.card V := by
    intro F
    have h0 : ∀ a : Fin F.count, 0 < (F.cycle a).length := fun a => by
      have := (F.cycle a).length_ge_three; omega
    let f : Fin F.count → V := fun a => (F.cycle a).vertex ⟨0, h0 a⟩
    have hf : Function.Injective f := by
      intro a b hab
      by_contra hne
      exact F.globally_disjoint a b _ _ hne hab
    simpa using Fintype.card_le_of_injective f hf
  let P : ℕ → Prop := fun n => ∃ F : IndependentOddCycleFamily G, F.count = n
  have hP0 : P 0 := ⟨⟨0, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩, rfl⟩
  refine ⟨Nat.findGreatest P (Fintype.card V),
    Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0, fun F => ?_⟩
  exact Nat.le_findGreatest (hbound F) ⟨F, rfl⟩

theorem solution {Org V : Type*} [Fintype Org] [Fintype V]
    (E : Economy Org V) (hE : E.WellFormed) (t : ℕ)
    (hpairwise : E.graph.cycleBound = 2)
    (htype : HasTypeRepresentation E.graph t) :
    HasSupplementedCoreAtMost E t := by
  obtain ⟨ν, hν⟩ := KidneyCoreAux.exists_oddCycleNumber E.graph
  have hle := lemma_10 E.graph t ν htype hν
  obtain ⟨⟨k, hk, A, X, hX, -⟩, -⟩ := theorem_2 E hE ν hpairwise hν
  exact ⟨k, hk.trans hle, A, X, hX⟩
