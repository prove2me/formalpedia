-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10057
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:25:29.689176+00:00
-- url     : https://prove2.me/submissions/83a5b561-df07-4a4c-9e6c-2dfe7fcbad13

import Theorems.hex_e8.hex_53.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s0
import Theorems.hex_45.hex_16.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s1
import Theorems.hex_c0.hex_8b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s2
import Theorems.hex_d3.hex_fb.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s3
import Theorems.hex_95.hex_cd.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s4
import Theorems.hex_a0.hex_88.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s5
import Theorems.hex_f2.hex_46.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s6
import Theorems.hex_67.hex_11.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s7
import Theorems.hex_4f.hex_81.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s8
import Theorems.hex_7a.hex_d7.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s9
import Theorems.hex_f3.hex_8d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s10
import Theorems.hex_50.hex_09.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s11
import Theorems.hex_cf.hex_37.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s12
import Theorems.hex_51.hex_0f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s13
import Theorems.hex_a9.hex_3c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s14
import Theorems.hex_8c.hex_2b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s15
import Theorems.hex_a3.hex_cb.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s16
import Theorems.hex_e4.hex_a3.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s17
import Theorems.hex_48.hex_6a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s18
import Theorems.hex_7a.hex_69.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10057_s19
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10057 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, false, true]]) : False := by
  have h0 := collision_c10057_s0 p hpa hpb X hX
  have h1 := collision_c10057_s1 p hpa hpb X hX h0
  have h2 := collision_c10057_s2 p hpa hpb X hX h1
  have h3 := collision_c10057_s3 p hpa hpb X hX h2
  have h4 := collision_c10057_s4 p hpa hpb X hX h3
  have h5 := collision_c10057_s5 p hpa hpb X hX h4
  have h6 := collision_c10057_s6 p hpa hpb X hX h5
  have h7 := collision_c10057_s7 p hpa hpb X hX h6
  have h8 := collision_c10057_s8 p hpa hpb X hX h7
  have h9 := collision_c10057_s9 p hpa hpb X hX h8
  have h10 := collision_c10057_s10 p hpa hpb X hX h9
  have h11 := collision_c10057_s11 p hpa hpb X hX h10
  have h12 := collision_c10057_s12 p hpa hpb X hX h11
  have h13 := collision_c10057_s13 p hpa hpb X hX h12
  have h14 := collision_c10057_s14 p hpa hpb X hX h13
  have h15 := collision_c10057_s15 p hpa hpb X hX h14
  have h16 := collision_c10057_s16 p hpa hpb X hX h15
  have h17 := collision_c10057_s17 p hpa hpb X hX h16
  have h18 := collision_c10057_s18 p hpa hpb X hX h17
  exact collision_c10057_s19 p hpa hpb X hX h18

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, false, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10057 p hpa hpb X hX

#print axioms solution
