-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c301086
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:44:44.469867+00:00
-- url     : https://prove2.me/submissions/4cc799ba-65eb-4f0e-852f-5ce851fa9813

import Theorems.hex_60.hex_ff.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301086_s0
import Theorems.hex_6d.hex_a3.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301086_s1
import Theorems.hex_1b.hex_2d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301086_s2
import Theorems.hex_44.hex_5d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301086_s3
import Theorems.hex_46.hex_ef.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301086_s4
import Theorems.hex_8d.hex_e3.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301086_s5
import Theorems.hex_ac.hex_c3.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301086_s6
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem solution (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]]) : False := by
  have h0 := collision_c301086_s0 p hpa hpb X hX
  have h1 := collision_c301086_s1 p hpa hpb X hX h0
  have h2 := collision_c301086_s2 p hpa hpb X hX h1
  have h3 := collision_c301086_s3 p hpa hpb X hX h2
  have h4 := collision_c301086_s4 p hpa hpb X hX h3
  have h5 := collision_c301086_s5 p hpa hpb X hX h4
  exact collision_c301086_s6 p hpa hpb X hX h5
