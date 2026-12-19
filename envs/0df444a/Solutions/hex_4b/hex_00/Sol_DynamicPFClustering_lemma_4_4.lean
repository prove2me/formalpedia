-- Prove2me | solution 1 for DynamicPFClustering.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:39:42.277545+00:00
-- url     : https://prove2.me/submissions/d5898637-14a1-4f51-a2b2-d80569a5c2a3

import Definitions.hex_8c.hex_ac.Def_DynamicPFClustering_Replacement

set_option autoImplicit false

open DynamicPFClustering

theorem p3_oad_card {X : Type*} [DecidableEq X] (old : CenterSet X) (o : X) (req out : CenterSet X)
    (h : OpenAndDrop old o req out) : out.card = old.card := by
  rcases h with ⟨_, rfl⟩ | ⟨ho, d, hd, _, rfl⟩
  · rfl
  · rw [Finset.card_erase_of_mem hd, Finset.card_insert_of_notMem ho]; rfl

theorem solution {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    {P : Problem Agent X} {k : ℕ} (run : ReplacementExecution P k) :
    (run.round 0).before.centers.card = k ∧ ∀ t, (run.round t).after.centers.card = k := by
  have h0 : (run.round 0).before.centers.card = k := run.initial.2.2.2.2
  have hstep : ∀ t, (run.round t).before.centers.card = k →
      (run.round t).after.centers.card = k := by
    intro t ht
    obtain ⟨_, _, hI, hD⟩ := run.valid t
    have h1 : (run.round t).afterInsertion.centers.card = k := by
      obtain ⟨_, fresh, _, _, _, _, hc⟩ := hI
      rcases hc with ⟨_, hc⟩ | ⟨_, hc⟩
      · rw [hc, ht]
      · rw [p3_oad_card _ _ _ _ hc, ht]
    obtain ⟨_, fresh, _, _, _, _, hc⟩ := hD
    rcases hc with ⟨_, hc⟩ | ⟨_, hc⟩
    · rw [hc, h1]
    · rw [p3_oad_card _ _ _ _ hc, h1]
  have hb : ∀ t, (run.round t).before.centers.card = k := by
    intro t
    induction t with
    | zero => exact h0
    | succ n ih => rw [run.continuous n]; exact hstep n ih
  exact ⟨h0, fun t => hstep t (hb t)⟩
