-- Prove2me | solution 1 for LangtonsAnt.singleF_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:23.355293+00:00
-- url     : https://prove2.me/submissions/f9fb4a9b-d1bf-49ad-8629-fb5179e57dcd

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway
import Theorems.hex_d3.hex_7f.Thm_LangtonsAnt_findSparse_sound
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add

open LangtonsAnt in
theorem solution {fuel : Nat} {cells : List Cell} (h : singleF fuel cells = true) : Good cells := by
  obtain ⟨w, hf⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨D, R, hc⟩ := findSparse_sound fuel (initC cells) none 0 w hf
  rw [initC_abs] at hc
  refine ⟨w, P * D, fun j => ?_⟩
  have key := hc.highway P_pos j
  rw [← run_add, ← run_add, ← Nat.add_assoc] at key
  exact key
