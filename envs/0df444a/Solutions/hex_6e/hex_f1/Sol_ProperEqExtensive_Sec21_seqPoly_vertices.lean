-- Prove2me | solution 1 for ProperEqExtensive.Sec21.seqPoly_vertices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:35:27.706724+00:00
-- url     : https://prove2.me/submissions/f82a5a2e-2f9b-4cf3-bf72-df06ebcf9ead

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_f5.hex_47.Thm_ProperEqExtensive_Sec21_seqPoly_eq_hull
import Theorems.hex_b2.hex_b2.Thm_ProperEqExtensive_Sec21_pure_extreme

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem seqPoly_vertices' (T : TFDP) :
    Set.extremePoints ℝ T.seqPoly = (↑T.pure : Set (Fin T.m → ℝ)) := by
  apply le_antisymm
  · rw [seqPoly_eq_hull T]
    exact extremePoints_convexHull_subset
  · intro s hs
    exact pure_extreme T s hs

end ProperEqExtensive.Sec21

open ProperEqExtensive in
theorem solution (T : TFDP) :
    Set.extremePoints ℝ T.seqPoly = (↑T.pure : Set (Fin T.m → ℝ)) :=
  ProperEqExtensive.Sec21.seqPoly_vertices' T
