-- Prove2me | solution 1 for LangtonsAnt.one_black_cell_origin
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:38:43.063818+00:00
-- url     : https://prove2.me/submissions/605b0e8d-394d-44dd-9167-0378172f101e

import Definitions.hex_40.hex_ea.Def_LangtonsAnt_TwoCells
import Theorems.hex_6e.hex_a8.Thm_LangtonsAnt_Agree_run
import Theorems.hex_39.hex_1b.Thm_LangtonsAnt_check0_sound
import Theorems.hex_1a.hex_68.Thm_LangtonsAnt_exists_min
import Theorems.hex_e7.hex_72.Thm_LangtonsAnt_first_cell

open LangtonsAnt in
theorem solution (hB : blankCheck = true)
    (hN : ∀ t, t < P * 141 → ∃ toks, checkNear t toks = true)
    (hF : ∀ j, j < P → ∃ toks, checkFar j toks = true)
    (a : Cell) : Good [a] := by
  by_cases hv : ∃ t, bpos t = a
  · obtain ⟨ta, h0, hmin⟩ := exists_min _ hv
    exact (first_cell hB hN hF a ta h0 hmin).1
  · have hag : Agree (fun z => z ≠ a) (ofCells []) (ofCells [a]) :=
      agree_ofCells (fun z hz => by simp [hz])
    exact ⟨.mm, (check0_sound hB).of_pos_eq (fun t =>
      ((hag.run t (fun j _ e => hv ⟨j, e⟩)).pos).symm)⟩
