-- Prove2me | solution 1 for CatalyticNC2.round_eq_of_valueWithin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:00:17.723097+00:00
-- url     : https://prove2.me/submissions/1de2d6ce-9a10-40dd-8725-75b338753cfd

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
open CatalyticNC2

theorem solution (C : Circuit) (x : List Bool) (d g : ℕ) (v : Bool)
    (h : C.valueWithin x d g = some v) :
    ∀ t, d ≤ t → C.round x t g = v := by
  induction d generalizing g v with
  | zero =>
    intro t _
    rcases hg : C[g]? with _ | (i | b | ⟨f, l, r⟩)
    · simp [Circuit.valueWithin, hg] at h
    · have hx : x[i]? = some v := by simpa [Circuit.valueWithin, hg] using h
      cases t <;> simp [Circuit.round, hg, List.getD_eq_getElem?_getD, hx]
    · have hb : b = v := by simpa [Circuit.valueWithin, hg] using h
      cases t <;> simp [Circuit.round, hg, hb]
    · simp [Circuit.valueWithin, hg] at h
  | succ d ih =>
    intro t ht
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have ht' : d ≤ t := by omega
    rcases hg : C[g]? with _ | (i | b | ⟨f, l, r⟩)
    · simp [Circuit.valueWithin, hg] at h
    · have hx : x[i]? = some v := by simpa [Circuit.valueWithin, hg] using h
      simp [Circuit.round, hg, List.getD_eq_getElem?_getD, hx]
    · have hb : b = v := by simpa [Circuit.valueWithin, hg] using h
      simp [Circuit.round, hg, hb]
    · rw [Circuit.valueWithin, hg] at h
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp [Circuit.round, hg, ih l a ha t ht', ih r b hb t ht']
