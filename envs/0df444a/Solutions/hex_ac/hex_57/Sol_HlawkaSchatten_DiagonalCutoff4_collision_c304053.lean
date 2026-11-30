-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c304053
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:45:05.466493+00:00
-- url     : https://prove2.me/submissions/fea38feb-7512-4bd4-b4e1-bf65edca4295

import Theorems.hex_63.hex_09.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304053_s0
import Theorems.hex_a6.hex_a7.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304053_s1
import Theorems.hex_8f.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304053_s2
import Theorems.hex_37.hex_19.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304053_s3
import Theorems.hex_e5.hex_af.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304053_s4
import Theorems.hex_69.hex_36.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304053_s5
import Theorems.hex_2a.hex_dd.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304053_s6
import Theorems.hex_38.hex_b6.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304053_s7
import Theorems.hex_8b.hex_76.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304053_s8
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c304053 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]]) : False := by
  have h0 := collision_c304053_s0 p hpa hpb X hX
  have h1 := collision_c304053_s1 p hpa hpb X hX h0
  have h2 := collision_c304053_s2 p hpa hpb X hX h1
  have h3 := collision_c304053_s3 p hpa hpb X hX h2
  have h4 := collision_c304053_s4 p hpa hpb X hX h3
  have h5 := collision_c304053_s5 p hpa hpb X hX h4
  have h6 := collision_c304053_s6 p hpa hpb X hX h5
  have h7 := collision_c304053_s7 p hpa hpb X hX h6
  exact collision_c304053_s8 p hpa hpb X hX h7

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c304053 p hpa hpb X hX

#print axioms solution
