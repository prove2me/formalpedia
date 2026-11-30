-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10050
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:19:22.587927+00:00
-- url     : https://prove2.me/submissions/4b2715ef-1167-47d4-b7e1-e2987d31ddba

import Theorems.hex_b0.hex_f6.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10050_s0
import Theorems.hex_46.hex_20.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10050_s1
import Theorems.hex_d1.hex_a0.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10050_s2
import Theorems.hex_c1.hex_87.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10050_s3
import Theorems.hex_4d.hex_8e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10050_s4
import Theorems.hex_0f.hex_7f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10050_s5
import Theorems.hex_f9.hex_38.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10050_s6
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10050 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, true, false]]) : False := by
  have h0 := collision_c10050_s0 p hpa hpb X hX
  have h1 := collision_c10050_s1 p hpa hpb X hX h0
  have h2 := collision_c10050_s2 p hpa hpb X hX h1
  have h3 := collision_c10050_s3 p hpa hpb X hX h2
  have h4 := collision_c10050_s4 p hpa hpb X hX h3
  have h5 := collision_c10050_s5 p hpa hpb X hX h4
  exact collision_c10050_s6 p hpa hpb X hX h5

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, true, false]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10050 p hpa hpb X hX

#print axioms solution
