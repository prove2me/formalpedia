-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10054
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:22:27.716999+00:00
-- url     : https://prove2.me/submissions/d4dc5e15-1b54-4441-81f8-9a7c81ec0416

import Theorems.hex_51.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10054_s0
import Theorems.hex_53.hex_48.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10054_s1
import Theorems.hex_b7.hex_a1.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10054_s2
import Theorems.hex_5a.hex_5a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10054_s3
import Theorems.hex_6c.hex_fb.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10054_s4
import Theorems.hex_6c.hex_65.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10054_s5
import Theorems.hex_e6.hex_38.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10054_s6
import Theorems.hex_57.hex_6a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10054_s7
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10054 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]]) : False := by
  have h0 := collision_c10054_s0 p hpa hpb X hX
  have h1 := collision_c10054_s1 p hpa hpb X hX h0
  have h2 := collision_c10054_s2 p hpa hpb X hX h1
  have h3 := collision_c10054_s3 p hpa hpb X hX h2
  have h4 := collision_c10054_s4 p hpa hpb X hX h3
  have h5 := collision_c10054_s5 p hpa hpb X hX h4
  have h6 := collision_c10054_s6 p hpa hpb X hX h5
  exact collision_c10054_s7 p hpa hpb X hX h6

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10054 p hpa hpb X hX

#print axioms solution
