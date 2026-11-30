-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c301060
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:39:30.599606+00:00
-- url     : https://prove2.me/submissions/9f69120d-bd2a-44b1-9f53-36406e1d563c

import Theorems.hex_fe.hex_ca.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301060_s0
import Theorems.hex_b0.hex_cf.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301060_s1
import Theorems.hex_63.hex_b7.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301060_s2
import Theorems.hex_9e.hex_60.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301060_s3
import Theorems.hex_5b.hex_7f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301060_s4
import Theorems.hex_ca.hex_7f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301060_s5
import Theorems.hex_b5.hex_6c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301060_s6
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem solution (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, false]]) : False := by
  have h0 := collision_c301060_s0 p hpa hpb X hX
  have h1 := collision_c301060_s1 p hpa hpb X hX h0
  have h2 := collision_c301060_s2 p hpa hpb X hX h1
  have h3 := collision_c301060_s3 p hpa hpb X hX h2
  have h4 := collision_c301060_s4 p hpa hpb X hX h3
  have h5 := collision_c301060_s5 p hpa hpb X hX h4
  exact collision_c301060_s6 p hpa hpb X hX h5
