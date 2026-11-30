-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10023
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:10:45.593058+00:00
-- url     : https://prove2.me/submissions/39819118-4e38-4028-848d-2032f369907f

import Theorems.hex_df.hex_65.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10023_s0
import Theorems.hex_d6.hex_2d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10023_s1
import Theorems.hex_2f.hex_56.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10023_s2
import Theorems.hex_ba.hex_32.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10023_s3
import Theorems.hex_8c.hex_bd.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10023_s4
import Theorems.hex_05.hex_8c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10023_s5
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10023 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]]) : False := by
  have h0 := collision_c10023_s0 p hpa hpb X hX
  have h1 := collision_c10023_s1 p hpa hpb X hX h0
  have h2 := collision_c10023_s2 p hpa hpb X hX h1
  have h3 := collision_c10023_s3 p hpa hpb X hX h2
  have h4 := collision_c10023_s4 p hpa hpb X hX h3
  exact collision_c10023_s5 p hpa hpb X hX h4

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10023 p hpa hpb X hX

#print axioms solution
