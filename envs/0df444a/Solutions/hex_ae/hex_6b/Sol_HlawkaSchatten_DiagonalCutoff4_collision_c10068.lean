-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10068
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:33:07.502604+00:00
-- url     : https://prove2.me/submissions/442cd064-3629-44b3-a018-9248a97f0902

import Theorems.hex_16.hex_bf.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10068_s0
import Theorems.hex_d6.hex_53.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10068_s1
import Theorems.hex_01.hex_09.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10068_s2
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10068 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, false, false]]) : False := by
  have h0 := collision_c10068_s0 p hpa hpb X hX
  have h1 := collision_c10068_s1 p hpa hpb X hX h0
  exact collision_c10068_s2 p hpa hpb X hX h1

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, false], ![true, false, false]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10068 p hpa hpb X hX

#print axioms solution
