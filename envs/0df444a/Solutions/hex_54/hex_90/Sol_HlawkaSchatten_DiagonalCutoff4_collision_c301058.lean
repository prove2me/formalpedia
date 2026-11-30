-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c301058
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:35:06.495455+00:00
-- url     : https://prove2.me/submissions/67328984-e274-4b93-815a-5398b371c881

import Theorems.hex_74.hex_65.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301058_s0
import Theorems.hex_36.hex_5b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301058_s1
import Theorems.hex_83.hex_e7.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301058_s2
import Theorems.hex_7c.hex_86.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301058_s3
import Theorems.hex_e7.hex_a5.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301058_s4
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem solution (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, true, false]]) : False := by
  have h0 := collision_c301058_s0 p hpa hpb X hX
  have h1 := collision_c301058_s1 p hpa hpb X hX h0
  have h2 := collision_c301058_s2 p hpa hpb X hX h1
  have h3 := collision_c301058_s3 p hpa hpb X hX h2
  exact collision_c301058_s4 p hpa hpb X hX h3
