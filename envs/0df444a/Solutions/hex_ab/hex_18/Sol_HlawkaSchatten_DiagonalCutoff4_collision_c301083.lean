-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c301083
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:44:10.402501+00:00
-- url     : https://prove2.me/submissions/8ab871ba-1d7c-4a5f-b747-ae810ca1bf00

import Theorems.hex_c1.hex_59.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301083_s0
import Theorems.hex_e9.hex_df.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301083_s1
import Theorems.hex_e8.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301083_s2
import Theorems.hex_28.hex_c8.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301083_s3
import Theorems.hex_09.hex_0d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301083_s4
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem solution (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]]) : False := by
  have h0 := collision_c301083_s0 p hpa hpb X hX
  have h1 := collision_c301083_s1 p hpa hpb X hX h0
  have h2 := collision_c301083_s2 p hpa hpb X hX h1
  have h3 := collision_c301083_s3 p hpa hpb X hX h2
  exact collision_c301083_s4 p hpa hpb X hX h3
