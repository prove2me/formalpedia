-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10029
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:12:24.141462+00:00
-- url     : https://prove2.me/submissions/c74a5cac-13f6-4b2e-8bd4-60164433cb12

import Theorems.hex_8c.hex_c0.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10029_s0
import Theorems.hex_de.hex_14.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10029_s1
import Theorems.hex_bc.hex_ee.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10029_s2
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10029 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, false, true]]) : False := by
  have h0 := collision_c10029_s0 p hpa hpb X hX
  have h1 := collision_c10029_s1 p hpa hpb X hX h0
  exact collision_c10029_s2 p hpa hpb X hX h1

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, false, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10029 p hpa hpb X hX

#print axioms solution
