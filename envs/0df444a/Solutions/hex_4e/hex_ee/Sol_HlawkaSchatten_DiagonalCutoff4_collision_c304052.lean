-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c304052
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:44:58.029859+00:00
-- url     : https://prove2.me/submissions/73404ac2-4528-4628-b30b-5fb094dc7c15

import Theorems.hex_05.hex_63.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304052_s0
import Theorems.hex_8f.hex_a1.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304052_s1
import Theorems.hex_5e.hex_5d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304052_s2
import Theorems.hex_d2.hex_09.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304052_s3
import Theorems.hex_49.hex_6a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304052_s4
import Theorems.hex_ca.hex_7a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304052_s5
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c304052 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]]) : False := by
  have h0 := collision_c304052_s0 p hpa hpb X hX
  have h1 := collision_c304052_s1 p hpa hpb X hX h0
  have h2 := collision_c304052_s2 p hpa hpb X hX h1
  have h3 := collision_c304052_s3 p hpa hpb X hX h2
  have h4 := collision_c304052_s4 p hpa hpb X hX h3
  exact collision_c304052_s5 p hpa hpb X hX h4

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, false]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c304052 p hpa hpb X hX

#print axioms solution
