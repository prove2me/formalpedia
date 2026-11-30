-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10036
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:14:28.54174+00:00
-- url     : https://prove2.me/submissions/b6832b53-78f1-4270-8fd1-83650653369d

import Theorems.hex_c1.hex_e8.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10036_s0
import Theorems.hex_63.hex_4e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10036_s1
import Theorems.hex_cc.hex_55.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10036_s2
import Theorems.hex_90.hex_d3.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10036_s3
import Theorems.hex_c4.hex_b5.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10036_s4
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10036 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, false]]) : False := by
  have h0 := collision_c10036_s0 p hpa hpb X hX
  have h1 := collision_c10036_s1 p hpa hpb X hX h0
  have h2 := collision_c10036_s2 p hpa hpb X hX h1
  have h3 := collision_c10036_s3 p hpa hpb X hX h2
  exact collision_c10036_s4 p hpa hpb X hX h3

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, false]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10036 p hpa hpb X hX

#print axioms solution
