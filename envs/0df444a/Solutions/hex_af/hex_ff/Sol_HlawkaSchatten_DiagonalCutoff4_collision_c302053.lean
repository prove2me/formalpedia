-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c302053
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:17:57.305555+00:00
-- url     : https://prove2.me/submissions/040c1e67-f47c-4391-bbbb-ad968bbdb752

import Theorems.hex_19.hex_31.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302053_s0
import Theorems.hex_2f.hex_f2.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302053_s1
import Theorems.hex_5a.hex_57.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302053_s2
import Theorems.hex_d9.hex_e7.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302053_s3
import Theorems.hex_40.hex_0f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302053_s4
import Theorems.hex_bc.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302053_s5
import Theorems.hex_b1.hex_19.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302053_s6
import Theorems.hex_2f.hex_6e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302053_s7
import Theorems.hex_7c.hex_62.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302053_s8
import Theorems.hex_9a.hex_76.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302053_s9
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c302053 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]]) : False := by
  have h0 := collision_c302053_s0 p hpa hpb X hX
  have h1 := collision_c302053_s1 p hpa hpb X hX h0
  have h2 := collision_c302053_s2 p hpa hpb X hX h1
  have h3 := collision_c302053_s3 p hpa hpb X hX h2
  have h4 := collision_c302053_s4 p hpa hpb X hX h3
  have h5 := collision_c302053_s5 p hpa hpb X hX h4
  have h6 := collision_c302053_s6 p hpa hpb X hX h5
  have h7 := collision_c302053_s7 p hpa hpb X hX h6
  have h8 := collision_c302053_s8 p hpa hpb X hX h7
  exact collision_c302053_s9 p hpa hpb X hX h8

theorem solution (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c302053 p hpa hpb X hX

#print axioms solution
