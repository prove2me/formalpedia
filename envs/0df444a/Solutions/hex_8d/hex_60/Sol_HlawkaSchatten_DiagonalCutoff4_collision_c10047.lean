-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10047
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:17:54.723933+00:00
-- url     : https://prove2.me/submissions/f1bd54a3-4a46-421e-9167-1d13f29a3ba2

import Theorems.hex_4b.hex_61.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10047_s0
import Theorems.hex_d1.hex_61.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10047_s1
import Theorems.hex_82.hex_c4.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10047_s2
import Theorems.hex_78.hex_9c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10047_s3
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10047 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, true, true]]) : False := by
  have h0 := collision_c10047_s0 p hpa hpb X hX
  have h1 := collision_c10047_s1 p hpa hpb X hX h0
  have h2 := collision_c10047_s2 p hpa hpb X hX h1
  exact collision_c10047_s3 p hpa hpb X hX h2

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, true, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10047 p hpa hpb X hX

#print axioms solution
