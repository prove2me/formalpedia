-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10035
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:13:58.659434+00:00
-- url     : https://prove2.me/submissions/c91517ba-ae36-4384-9b07-30ba33f29fdf

import Theorems.hex_94.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10035_s0
import Theorems.hex_88.hex_37.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10035_s1
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10035 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![false, true, true]]) : False := by
  have h0 := collision_c10035_s0 p hpa hpb X hX
  exact collision_c10035_s1 p hpa hpb X hX h0

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![false, true, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10035 p hpa hpb X hX

#print axioms solution
