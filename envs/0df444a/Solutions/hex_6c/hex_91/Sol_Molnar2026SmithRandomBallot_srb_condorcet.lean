-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.srb_condorcet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:21:51.06902+00:00
-- url     : https://prove2.me/submissions/064221f1-2cef-432e-94ed-cb772db8fe42

import Mathlib
import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution {n : ℕ} {A : Finset α} {R : Profile α n} (hn : 0 < n)
    (hR : IsProfileOn A R) {x : α} (hx : IsCondorcetWinner R A x) : srb R A x = 1 := by
  obtain ⟨hxA, hbeat⟩ := hx
  have hsm : smith R A = {x} := by
    ext z
    simp only [smith, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hzA, h⟩
      have hdom : IsDominant R A {x} := by
        refine ⟨Finset.singleton_nonempty _, by simpa using hxA, ?_⟩
        intro a ha b hb hbn
        simp at ha hbn; subst ha
        exact hbeat b hb (by rintro rfl; exact hbn (by simp))
      have := h {x} (by simpa using hxA) hdom
      simpa using this
    · rintro rfl
      refine ⟨hxA, fun D hD hdom => ?_⟩
      by_contra hxD
      obtain ⟨⟨d, hd⟩, hDA, hdd⟩ := hdom
      have h1 := hdd d hd z hxA hxD
      have hne : d ≠ z := fun h => hxD (h ▸ hd)
      have h2 := hbeat d (hDA hd) hne
      unfold Beats at h1 h2
      omega
  have hall : ∀ i, top (R i) {x} = some x := by
    intro i
    have hmem : x ∈ R i := by
      have := (hR i).2; rw [← List.mem_toFinset, this]; exact hxA
    unfold top
    cases h : (R i).find? (fun y => decide (y ∈ ({x} : Finset α))) with
    | none =>
      rw [List.find?_eq_none] at h
      exact absurd (h x hmem) (by simp)
    | some a =>
      have := List.find?_some h
      simp at this; rw [this]
  have hc : topCount R (smith R A) x = n := by
    rw [hsm]; unfold topCount; simp [hall]
  unfold srb; rw [hc]
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
