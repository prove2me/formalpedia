-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10058
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:26:29.678935+00:00
-- url     : https://prove2.me/submissions/825d6bc0-aac3-44ca-bdae-545291cb04bf

import Theorems.hex_c5.hex_61.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10058_s0
import Theorems.hex_b0.hex_9d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10058_s1
import Theorems.hex_02.hex_4c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10058_s2
import Theorems.hex_ca.hex_6c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10058_s3
import Theorems.hex_6b.hex_f8.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10058_s4
import Theorems.hex_16.hex_10.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10058_s5
import Theorems.hex_0a.hex_e6.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10058_s6
import Theorems.hex_72.hex_d9.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10058_s7
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10058 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, true, false]]) : False := by
  have h0 := collision_c10058_s0 p hpa hpb X hX
  have h1 := collision_c10058_s1 p hpa hpb X hX h0
  have h2 := collision_c10058_s2 p hpa hpb X hX h1
  have h3 := collision_c10058_s3 p hpa hpb X hX h2
  have h4 := collision_c10058_s4 p hpa hpb X hX h3
  have h5 := collision_c10058_s5 p hpa hpb X hX h4
  have h6 := collision_c10058_s6 p hpa hpb X hX h5
  exact collision_c10058_s7 p hpa hpb X hX h6

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, true, false]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10058 p hpa hpb X hX

#print axioms solution
