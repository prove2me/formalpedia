-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10083
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:37:41.03619+00:00
-- url     : https://prove2.me/submissions/f75e68de-1bb6-4f5e-b234-45937f1fa2e2

import Theorems.hex_bd.hex_65.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10083_s0
import Theorems.hex_89.hex_a8.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10083_s1
import Theorems.hex_66.hex_9a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10083_s2
import Theorems.hex_30.hex_72.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10083_s3
import Theorems.hex_7b.hex_70.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10083_s4
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10083 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]]) : False := by
  have h0 := collision_c10083_s0 p hpa hpb X hX
  have h1 := collision_c10083_s1 p hpa hpb X hX h0
  have h2 := collision_c10083_s2 p hpa hpb X hX h1
  have h3 := collision_c10083_s3 p hpa hpb X hX h2
  exact collision_c10083_s4 p hpa hpb X hX h3

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10083 p hpa hpb X hX

#print axioms solution
