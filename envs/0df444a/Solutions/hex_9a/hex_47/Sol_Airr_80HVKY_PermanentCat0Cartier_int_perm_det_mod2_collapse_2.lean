-- Prove2me | solution 2 for Airr_80HVKY.PermanentCat0Cartier.int_perm_det_mod2_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:29:04.874748+00:00
-- url     : https://prove2.me/submissions/3e6fb58a-28a3-4531-95d0-d408791c3a10

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution (perms : List (Bool × Int)) :
    (sumPerInt perms - sumDetInt perms) % 2 = 0 := by
  induction perms with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨sgn, v⟩
      simp only [sumPerInt, sumDetInt]
      cases sgn
      · simp; omega
      · simp; omega
