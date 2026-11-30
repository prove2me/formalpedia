-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10032
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:13:26.467995+00:00
-- url     : https://prove2.me/submissions/dddcd323-e5f5-4ce2-8c13-f432584a65d9

import Theorems.hex_3d.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10032_s0
import Theorems.hex_77.hex_b2.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10032_s1
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10032 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![false, false, false]]) : False := by
  have h0 := collision_c10032_s0 p hpa hpb X hX
  exact collision_c10032_s1 p hpa hpb X hX h0

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![false, false, false]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10032 p hpa hpb X hX

#print axioms solution
