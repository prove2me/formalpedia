-- Prove2me | solution 1 for LangtonsAnt.shiftChk_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:54.998063+00:00
-- url     : https://prove2.me/submissions/47078822-3c12-4082-8aaf-8876b0aaeeba

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker

open LangtonsAnt in
theorem solution {blkF blkG : List Cell} {f g : Cell → Bool} {v : Cell} {A : Cell → Bool}
    (hF : ∀ z, f z = true → z ∈ blkF) (hG : ∀ z, g z = true → z ∈ blkG)
    (h : shiftChk blkF blkG f g v A = true) : ∀ z, A z = true → g (z + v) = f z := by
  unfold shiftChk at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  intro z hz
  cases hf : f z with
  | true =>
    have := h1 z (hF z hf)
    rw [hz] at this
    simpa using this
  | false =>
    cases hg : g (z + v) with
    | false => rfl
    | true =>
      have := h2 (z + v) (hG _ hg)
      rw [Cell.add_sub_cancel, hz, hf] at this
      simp at this
