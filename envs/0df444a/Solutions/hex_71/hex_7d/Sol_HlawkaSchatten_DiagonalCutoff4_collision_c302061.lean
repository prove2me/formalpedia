-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c302061
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:24:15.460244+00:00
-- url     : https://prove2.me/submissions/c846def1-1bf0-43a8-ba30-6362001a22a0

import Theorems.hex_52.hex_9f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302061_s0
import Theorems.hex_32.hex_45.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302061_s1
import Theorems.hex_c9.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302061_s2
import Theorems.hex_90.hex_18.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302061_s3
import Theorems.hex_92.hex_c3.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302061_s4
import Theorems.hex_75.hex_c7.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302061_s5
import Theorems.hex_50.hex_59.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302061_s6
import Theorems.hex_b8.hex_73.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302061_s7
import Theorems.hex_fe.hex_a6.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302061_s8
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c302061 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]]) : False := by
  have h0 := collision_c302061_s0 p hpa hpb X hX
  have h1 := collision_c302061_s1 p hpa hpb X hX h0
  have h2 := collision_c302061_s2 p hpa hpb X hX h1
  have h3 := collision_c302061_s3 p hpa hpb X hX h2
  have h4 := collision_c302061_s4 p hpa hpb X hX h3
  have h5 := collision_c302061_s5 p hpa hpb X hX h4
  have h6 := collision_c302061_s6 p hpa hpb X hX h5
  have h7 := collision_c302061_s7 p hpa hpb X hX h6
  exact collision_c302061_s8 p hpa hpb X hX h7

theorem solution (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c302061 p hpa hpb X hX

#print axioms solution
