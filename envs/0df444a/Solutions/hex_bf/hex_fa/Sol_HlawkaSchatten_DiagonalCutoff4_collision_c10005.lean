-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10005
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:05:22.772522+00:00
-- url     : https://prove2.me/submissions/4e176f06-0248-4e48-aef9-e42f6f8143d4

import Theorems.hex_2a.hex_27.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10005_s0
import Theorems.hex_f5.hex_1a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10005_s1
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10005 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, false, true]]) : False := by
  have h0 := collision_c10005_s0 p hpa hpb X hX
  exact collision_c10005_s1 p hpa hpb X hX h0

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, false, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10005 p hpa hpb X hX

#print axioms solution
