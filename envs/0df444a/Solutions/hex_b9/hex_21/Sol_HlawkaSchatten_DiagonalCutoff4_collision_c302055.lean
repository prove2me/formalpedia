-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c302055
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:22:44.453989+00:00
-- url     : https://prove2.me/submissions/f88e9b38-a7dc-4308-a964-283c80a6172a

import Theorems.hex_8e.hex_79.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302055_s0
import Theorems.hex_18.hex_de.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302055_s1
import Theorems.hex_a3.hex_c4.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302055_s2
import Theorems.hex_a8.hex_81.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302055_s3
import Theorems.hex_0f.hex_52.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302055_s4
import Theorems.hex_98.hex_d9.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302055_s5
import Theorems.hex_11.hex_9c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302055_s6
import Theorems.hex_28.hex_a5.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302055_s7
import Theorems.hex_d8.hex_bd.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302055_s8
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c302055 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]]) : False := by
  have h0 := collision_c302055_s0 p hpa hpb X hX
  have h1 := collision_c302055_s1 p hpa hpb X hX h0
  have h2 := collision_c302055_s2 p hpa hpb X hX h1
  have h3 := collision_c302055_s3 p hpa hpb X hX h2
  have h4 := collision_c302055_s4 p hpa hpb X hX h3
  have h5 := collision_c302055_s5 p hpa hpb X hX h4
  have h6 := collision_c302055_s6 p hpa hpb X hX h5
  have h7 := collision_c302055_s7 p hpa hpb X hX h6
  exact collision_c302055_s8 p hpa hpb X hX h7

theorem solution (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c302055 p hpa hpb X hX

#print axioms solution
