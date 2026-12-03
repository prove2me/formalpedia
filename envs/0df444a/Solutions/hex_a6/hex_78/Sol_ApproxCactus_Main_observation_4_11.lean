-- Prove2me | solution 1 for ApproxCactus.Main.observation_4_11
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:52:54.620592+00:00
-- url     : https://prove2.me/submissions/66c45b21-730b-4535-8d33-3aceec9f716a

import Definitions.hex_1b.hex_ff.Def_ApproxCactus_Main_Separations

open ApproxCactus.Main
set_option autoImplicit false

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s t : Finset V × Finset V) (hs : IsSep G s) (ht : IsSep G t) (ε : ℕ) :
    (Close ε s t → EditDistLe (2 * ε) s t) ∧ (EditDistLe ε s t → Close ε s t) := by
  constructor
  · rintro ⟨⟨hAC, hDB⟩, ⟨hCA, hBD⟩⟩
    constructor
    · calc
        (symmDiff s.1 t.1).card ≤ (s.1 \ t.1).card + (t.1 \ s.1).card := by
          rw [Finset.symmDiff_def]
          exact Finset.card_union_le _ _
        _ ≤ 2 * ε := by simpa [two_mul] using Nat.add_le_add hAC hCA
    · calc
        (symmDiff s.2 t.2).card ≤ (s.2 \ t.2).card + (t.2 \ s.2).card := by
          rw [Finset.symmDiff_def]
          exact Finset.card_union_le _ _
        _ ≤ 2 * ε := by simpa [two_mul] using Nat.add_le_add hBD hDB
  · rintro ⟨hAC, hBD⟩
    have hleft (A B : Finset V) : (A \ B).card ≤ (symmDiff A B).card :=
      Finset.card_le_card (by intro x hx; exact Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)))
    have hright (A B : Finset V) : (B \ A).card ≤ (symmDiff A B).card :=
      Finset.card_le_card (by intro x hx; exact Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hx)))
    exact ⟨⟨(hleft _ _).trans hAC, (hright _ _).trans hBD⟩,
      ⟨(hright _ _).trans hAC, (hleft _ _).trans hBD⟩⟩
