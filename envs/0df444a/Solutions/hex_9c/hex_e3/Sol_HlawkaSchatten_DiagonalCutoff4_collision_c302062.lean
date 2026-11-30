-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c302062
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:25:03.736496+00:00
-- url     : https://prove2.me/submissions/776b871b-7fae-4473-8618-8bd7cb824997

import Theorems.hex_c3.hex_b3.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302062_s0
import Theorems.hex_87.hex_2e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302062_s1
import Theorems.hex_5f.hex_e3.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302062_s2
import Theorems.hex_6e.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302062_s3
import Theorems.hex_3d.hex_9c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302062_s4
import Theorems.hex_e5.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302062_s5
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c302062 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]]) : False := by
  have h0 := collision_c302062_s0 p hpa hpb X hX
  have h1 := collision_c302062_s1 p hpa hpb X hX h0
  have h2 := collision_c302062_s2 p hpa hpb X hX h1
  have h3 := collision_c302062_s3 p hpa hpb X hX h2
  have h4 := collision_c302062_s4 p hpa hpb X hX h3
  exact collision_c302062_s5 p hpa hpb X hX h4

theorem solution (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c302062 p hpa hpb X hX

#print axioms solution
