-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10053
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:20:57.916004+00:00
-- url     : https://prove2.me/submissions/56a6dc88-0de3-4b11-ad86-a442eb2b95db

import Theorems.hex_b2.hex_b8.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10053_s0
import Theorems.hex_46.hex_56.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10053_s1
import Theorems.hex_89.hex_d8.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10053_s2
import Theorems.hex_53.hex_66.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10053_s3
import Theorems.hex_7b.hex_86.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10053_s4
import Theorems.hex_40.hex_9d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10053_s5
import Theorems.hex_83.hex_5d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10053_s6
import Theorems.hex_80.hex_cf.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10053_s7
import Theorems.hex_8a.hex_a7.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10053_s8
import Theorems.hex_34.hex_19.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10053_s9
import Theorems.hex_c5.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10053_s10
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10053 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]]) : False := by
  have h0 := collision_c10053_s0 p hpa hpb X hX
  have h1 := collision_c10053_s1 p hpa hpb X hX h0
  have h2 := collision_c10053_s2 p hpa hpb X hX h1
  have h3 := collision_c10053_s3 p hpa hpb X hX h2
  have h4 := collision_c10053_s4 p hpa hpb X hX h3
  have h5 := collision_c10053_s5 p hpa hpb X hX h4
  have h6 := collision_c10053_s6 p hpa hpb X hX h5
  have h7 := collision_c10053_s7 p hpa hpb X hX h6
  have h8 := collision_c10053_s8 p hpa hpb X hX h7
  have h9 := collision_c10053_s9 p hpa hpb X hX h8
  exact collision_c10053_s10 p hpa hpb X hX h9

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10053 p hpa hpb X hX

#print axioms solution
