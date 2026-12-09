-- Prove2me | solution 1 for MindUpload.MatchRepair.exactSingleSwapRepairV2
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T18:31:47.746614+00:00
-- url     : https://prove2.me/submissions/656b4067-515b-4fbd-8be9-10c92b9b8eb4

import Definitions.hex_6f.hex_15.Def_MindUpload_MatchRepair_LedgerFits
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MindUpload.MatchRepair

private lemma fits_iff (w : Ledger) :
    Fits w ↔ w.p + w.q = w.r + w.s ∧ w.r + w.s = w.t + w.u := by
  constructor
  · rintro ⟨a, b, c, d, hp, hq, hr, hs, ht, hu⟩
    constructor <;> linarith
  · intro ⟨h1, h2⟩
    refine ⟨(w.p + w.t - w.s) / 2, w.p - (w.p + w.t - w.s) / 2,
      w.r - (w.p + w.t - w.s) / 2,
      w.s - (w.p - (w.p + w.t - w.s) / 2), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem solution (v w : Ledger) :
    (Near v w ∧ Fits w) ↔ Candidates v w := by
  constructor
  · rintro ⟨hNear, hFits⟩
    obtain ⟨h1, h2⟩ := (fits_iff w).mp hFits
    rcases hNear with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩
    · subst hx
      have h1' : x + v.q = v.r + v.s := h1
      have h2' : v.r + v.s = v.t + v.u := h2
      refine Or.inl ⟨h2', Or.inl ?_⟩
      have hxeq : x = v.r + v.s - v.q := by linarith
      rw [hxeq]
    · subst hx
      have h1' : v.p + x = v.r + v.s := h1
      have h2' : v.r + v.s = v.t + v.u := h2
      refine Or.inl ⟨h2', Or.inr ?_⟩
      have hxeq : x = v.r + v.s - v.p := by linarith
      rw [hxeq]
    · subst hx
      have h1' : v.p + v.q = x + v.s := h1
      have h2' : x + v.s = v.t + v.u := h2
      refine Or.inr (Or.inl ⟨by linarith, Or.inl ?_⟩)
      have hxeq : x = v.p + v.q - v.s := by linarith
      rw [hxeq]
    · subst hx
      have h1' : v.p + v.q = v.r + x := h1
      have h2' : v.r + x = v.t + v.u := h2
      refine Or.inr (Or.inl ⟨by linarith, Or.inr ?_⟩)
      have hxeq : x = v.p + v.q - v.r := by linarith
      rw [hxeq]
    · subst hx
      have h1' : v.p + v.q = v.r + v.s := h1
      have h2' : v.r + v.s = x + v.u := h2
      refine Or.inr (Or.inr ⟨h1', Or.inl ?_⟩)
      have hxeq : x = v.p + v.q - v.u := by linarith
      rw [hxeq]
    · subst hx
      have h1' : v.p + v.q = v.r + v.s := h1
      have h2' : v.r + v.s = v.t + x := h2
      refine Or.inr (Or.inr ⟨h1', Or.inr ?_⟩)
      have hxeq : x = v.p + v.q - v.t := by linarith
      rw [hxeq]
  · intro hCand
    rcases hCand with ⟨heq, hw | hw⟩ | ⟨heq, hw | hw⟩ | ⟨heq, hw | hw⟩
    · subst hw
      refine ⟨Or.inl ⟨_, rfl⟩, (fits_iff _).mpr ⟨?_, ?_⟩⟩
      · show (v.r + v.s - v.q) + v.q = v.r + v.s
        linarith
      · show v.r + v.s = v.t + v.u
        exact heq
    · subst hw
      refine ⟨Or.inr (Or.inl ⟨_, rfl⟩), (fits_iff _).mpr ⟨?_, ?_⟩⟩
      · show v.p + (v.r + v.s - v.p) = v.r + v.s
        linarith
      · show v.r + v.s = v.t + v.u
        exact heq
    · subst hw
      refine ⟨Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), (fits_iff _).mpr ⟨?_, ?_⟩⟩
      · show v.p + v.q = (v.p + v.q - v.s) + v.s
        linarith
      · show (v.p + v.q - v.s) + v.s = v.t + v.u
        linarith
    · subst hw
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))), (fits_iff _).mpr ⟨?_, ?_⟩⟩
      · show v.p + v.q = v.r + (v.p + v.q - v.r)
        linarith
      · show v.r + (v.p + v.q - v.r) = v.t + v.u
        linarith
    · subst hw
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))),
        (fits_iff _).mpr ⟨?_, ?_⟩⟩
      · show v.p + v.q = v.r + v.s
        exact heq
      · show v.r + v.s = (v.p + v.q - v.u) + v.u
        linarith
    · subst hw
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))),
        (fits_iff _).mpr ⟨?_, ?_⟩⟩
      · show v.p + v.q = v.r + v.s
        exact heq
      · show v.r + v.s = v.t + (v.p + v.q - v.t)
        linarith
