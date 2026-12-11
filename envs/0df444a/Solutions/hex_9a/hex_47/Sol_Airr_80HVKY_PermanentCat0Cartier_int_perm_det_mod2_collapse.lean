-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.int_perm_det_mod2_collapse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:55:49.310748+00:00
-- url     : https://prove2.me/submissions/e5ed1995-6ea4-4f4f-b98a-fee5786e0475

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution (perms : List (Bool × Int)) :
    (sumPerInt perms - sumDetInt perms) % 2 = 0 := by
  induction perms with
  | nil => simp [sumPerInt, sumDetInt]
  | cons h tl ih =>
    obtain ⟨s, v⟩ := h
    cases s <;> simp only [sumPerInt, sumDetInt] <;> simp <;> omega
