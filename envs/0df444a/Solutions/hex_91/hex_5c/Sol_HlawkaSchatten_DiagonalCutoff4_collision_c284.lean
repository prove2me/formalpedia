-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c284
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T11:41:18.007605+00:00
-- url     : https://prove2.me/submissions/3450af1e-32ea-417f-bca5-8230ea59fef2

import Theorems.hex_0f.hex_d1.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c284_s0
import Theorems.hex_f7.hex_59.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c284_s1
import Theorems.hex_2a.hex_b9.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c284_s2
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 2, 1], ![0, 2, 1], ![1, 0, 2]] ![![true, true, true], ![true, true, true], ![true, false, true]]) : False := by
  have h0 := collision_c284_s0 p hpa hpb X hX
  have h1 := collision_c284_s1 p hpa hpb X hX h0
  exact collision_c284_s2 p hpa hpb X hX h0 h1
