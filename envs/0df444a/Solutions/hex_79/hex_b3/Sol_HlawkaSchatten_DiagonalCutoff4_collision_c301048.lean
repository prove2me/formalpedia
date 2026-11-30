-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c301048
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:27:38.928765+00:00
-- url     : https://prove2.me/submissions/841e3545-25c8-4838-aa1f-ff989c77cc04

import Theorems.hex_6b.hex_b5.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301048_s0
import Theorems.hex_39.hex_d0.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301048_s1
import Theorems.hex_7e.hex_74.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301048_s2
import Theorems.hex_2d.hex_d4.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301048_s3
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem solution (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, false]]) : False := by
  have h0 := collision_c301048_s0 p hpa hpb X hX
  have h1 := collision_c301048_s1 p hpa hpb X hX h0
  have h2 := collision_c301048_s2 p hpa hpb X hX h1
  exact collision_c301048_s3 p hpa hpb X hX h2
