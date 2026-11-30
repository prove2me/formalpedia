-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c301061
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:38:57.583569+00:00
-- url     : https://prove2.me/submissions/0c584ae2-f831-4893-9f49-9dcfc9ab8698

import Theorems.hex_08.hex_7b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301061_s0
import Theorems.hex_24.hex_55.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301061_s1
import Theorems.hex_8a.hex_b5.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301061_s2
import Theorems.hex_9a.hex_6e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301061_s3
import Theorems.hex_ce.hex_ea.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301061_s4
import Theorems.hex_de.hex_68.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301061_s5
import Theorems.hex_bb.hex_f7.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301061_s6
import Theorems.hex_4a.hex_92.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301061_s7
import Theorems.hex_22.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301061_s8
import Theorems.hex_4b.hex_ff.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301061_s9
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem solution (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]]) : False := by
  have h0 := collision_c301061_s0 p hpa hpb X hX
  have h1 := collision_c301061_s1 p hpa hpb X hX h0
  have h2 := collision_c301061_s2 p hpa hpb X hX h1
  have h3 := collision_c301061_s3 p hpa hpb X hX h2
  have h4 := collision_c301061_s4 p hpa hpb X hX h3
  have h5 := collision_c301061_s5 p hpa hpb X hX h4
  have h6 := collision_c301061_s6 p hpa hpb X hX h5
  have h7 := collision_c301061_s7 p hpa hpb X hX h6
  have h8 := collision_c301061_s8 p hpa hpb X hX h7
  exact collision_c301061_s9 p hpa hpb X hX h8
