-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c301054
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:32:05.579308+00:00
-- url     : https://prove2.me/submissions/6be989da-92b1-458b-9a91-7c7296f321df

import Theorems.hex_12.hex_b9.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301054_s0
import Theorems.hex_74.hex_7a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301054_s1
import Theorems.hex_e0.hex_76.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301054_s2
import Theorems.hex_be.hex_b0.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301054_s3
import Theorems.hex_4f.hex_36.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301054_s4
import Theorems.hex_d4.hex_cd.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301054_s5
import Theorems.hex_8b.hex_a4.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301054_s6
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem solution (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]]) : False := by
  have h0 := collision_c301054_s0 p hpa hpb X hX
  have h1 := collision_c301054_s1 p hpa hpb X hX h0
  have h2 := collision_c301054_s2 p hpa hpb X hX h1
  have h3 := collision_c301054_s3 p hpa hpb X hX h2
  have h4 := collision_c301054_s4 p hpa hpb X hX h3
  have h5 := collision_c301054_s5 p hpa hpb X hX h4
  exact collision_c301054_s6 p hpa hpb X hX h5
