-- Prove2me | solution 2 for StrongCosmicCensorship.schwarzschild_kretschmann
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T01:17:30.828255+00:00
-- url     : https://prove2.me/submissions/ffcaaf16-1d4b-47e8-b05b-efff83f5914d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d4.hex_02.Thm_StrongCosmicCensorship_schwarzschild_interior_coordinate_frame_contraction
import Theorems.hex_69.hex_08.Thm_GeneralRelativity_Schwarzschild_SchwarzschildSpacetime_ricci_flat_and_kretschmann

open StrongCosmicCensorship

theorem solution (M : ℝ) (hM : 0 < M)
    (x : Coords) (hx : x ∈ schwarzschildInterior M) :
    kretschmann (schwarzschild M) x = 48 * M ^ 2 / (x 1) ^ 6 := by
  have radius_pos : 0 < x 1 := hx.1
  calc
    kretschmann (schwarzschild M) x =
        ((⟨M⟩ : GeneralRelativity.Schwarzschild.SchwarzschildSpacetime).frameRiemann (x 1)).frameSumOfSquares :=
      schwarzschild_interior_coordinate_frame_contraction M hM x hx
    _ = 48 * M ^ 2 / (x 1) ^ 6 :=
      (GeneralRelativity.Schwarzschild.SchwarzschildSpacetime.ricci_flat_and_kretschmann ⟨M⟩).2 (x 1) (ne_of_gt radius_pos)
