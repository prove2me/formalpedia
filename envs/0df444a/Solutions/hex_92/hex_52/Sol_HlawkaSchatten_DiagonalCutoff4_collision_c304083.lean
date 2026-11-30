-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c304083
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:50:01.929+00:00
-- url     : https://prove2.me/submissions/e6900192-2fe3-4e39-bc2f-dda3ee85bf79

import Theorems.hex_ff.hex_01.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304083_s0
import Theorems.hex_ef.hex_42.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304083_s1
import Theorems.hex_b1.hex_bc.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304083_s2
import Theorems.hex_d0.hex_5a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304083_s3
import Theorems.hex_95.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304083_s4
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c304083 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]]) : False := by
  have h0 := collision_c304083_s0 p hpa hpb X hX
  have h1 := collision_c304083_s1 p hpa hpb X hX h0
  have h2 := collision_c304083_s2 p hpa hpb X hX h1
  have h3 := collision_c304083_s3 p hpa hpb X hX h2
  exact collision_c304083_s4 p hpa hpb X hX h3

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c304083 p hpa hpb X hX

#print axioms solution
