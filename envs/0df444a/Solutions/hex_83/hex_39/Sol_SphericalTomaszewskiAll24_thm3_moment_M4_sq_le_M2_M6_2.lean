-- Prove2me | solution 2 for SphericalTomaszewskiAll24.thm3_moment_M4_sq_le_M2_M6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:38:26.584806+00:00
-- url     : https://prove2.me/submissions/c683b86e-1df5-478f-875a-165dab2b41ef

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
import Theorems.hex_f2.hex_e1.Thm_SphericalTomaszewskiAll24_cauchy_schwarz_aux

open SphericalTomaszewskiAll24

theorem solution (xs : List Int) :
    let m2 := dotInt xs xs
    let m4 := dotInt xs (xs.map (fun x => x * x * x))
    let m6 := dotInt (xs.map (fun x => x * x * x)) (xs.map (fun x => x * x * x))
    m4 * m4 ≤ m2 * m6 := by
  exact cauchy_schwarz_aux xs (xs.map (fun x => x * x * x)) (List.length_map _).symm
