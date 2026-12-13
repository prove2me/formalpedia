-- Prove2me | solution 1 for DynApproxIdx.Main.native_published_old_count
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T22:49:52.890495+00:00
-- url     : https://prove2.me/submissions/9de6872f-a645-4a9c-a474-341f5bfb172d

import Definitions.hex_1e.hex_4b.Def_DynApproxIdx_Main_NativePublishedOldCount
import Theorems.hex_9e.hex_d9.Thm_DynApproxIdx_Main_native_parse_pack_count_growth

open DynApproxIdx.Main
open OrderedNameTable NumericParsePass NativeExecutePatchPair NativePublishedOldCount

theorem solution : NativePublishedOldCount.Spec := by
  intro bits σ B top root e x w side t L c hready words start root' L' g d hpublished
  rcases hready with ⟨_, _, _, hmodels, _, _, _, _, _⟩
  rcases hmodels with ⟨hvalid, _, _, _⟩
  rcases hpublished with ⟨_, _, _, _, _, _, hrows, _, _, _, _, _, _, _, _, _, _⟩
  have hcount := native_parse_pack_count_growth t (x.rows e side) hvalid
  calc
    count (pack t (x.rows e side)).2 ≤ count t + (x.rows e side).length := hcount
    _ ≤ count t + x.size e := Nat.add_le_add_left hrows _
