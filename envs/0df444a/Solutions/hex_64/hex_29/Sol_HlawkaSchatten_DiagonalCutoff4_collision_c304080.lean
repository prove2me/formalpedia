-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c304080
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:49:24.222289+00:00
-- url     : https://prove2.me/submissions/73e57686-5042-401e-baa8-a68026d64b62

import Theorems.hex_47.hex_da.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304080_s0
import Theorems.hex_1a.hex_5a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304080_s1
import Theorems.hex_98.hex_f3.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304080_s2
import Theorems.hex_70.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304080_s3
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c304080 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]]) : False := by
  have h0 := collision_c304080_s0 p hpa hpb X hX
  have h1 := collision_c304080_s1 p hpa hpb X hX h0
  have h2 := collision_c304080_s2 p hpa hpb X hX h1
  exact collision_c304080_s3 p hpa hpb X hX h2

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c304080 p hpa hpb X hX

#print axioms solution
