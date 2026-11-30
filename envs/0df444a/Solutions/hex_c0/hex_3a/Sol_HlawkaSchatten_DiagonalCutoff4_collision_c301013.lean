-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c301013
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:23:41.841899+00:00
-- url     : https://prove2.me/submissions/2dac6493-a570-4293-b750-745b4c67c129

import Theorems.hex_e8.hex_34.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301013_s0
import Theorems.hex_dc.hex_4d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301013_s1
import Theorems.hex_a1.hex_4a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301013_s2
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem solution (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, false, true], ![true, false, true]]) : False := by
  have h0 := collision_c301013_s0 p hpa hpb X hX
  have h1 := collision_c301013_s1 p hpa hpb X hX h0
  exact collision_c301013_s2 p hpa hpb X hX h1
