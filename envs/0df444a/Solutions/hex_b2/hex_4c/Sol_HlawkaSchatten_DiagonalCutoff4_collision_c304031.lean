-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c304031
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:38:16.145701+00:00
-- url     : https://prove2.me/submissions/0a469f09-60c8-4a5e-b3cf-251e83bf25d1

import Theorems.hex_2d.hex_73.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304031_s0
import Theorems.hex_22.hex_58.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304031_s1
import Theorems.hex_b4.hex_41.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304031_s2
import Theorems.hex_1f.hex_9f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304031_s3
import Theorems.hex_4a.hex_09.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304031_s4
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c304031 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]]) : False := by
  have h0 := collision_c304031_s0 p hpa hpb X hX
  have h1 := collision_c304031_s1 p hpa hpb X hX h0
  have h2 := collision_c304031_s2 p hpa hpb X hX h1
  have h3 := collision_c304031_s3 p hpa hpb X hX h2
  exact collision_c304031_s4 p hpa hpb X hX h3

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c304031 p hpa hpb X hX

#print axioms solution
