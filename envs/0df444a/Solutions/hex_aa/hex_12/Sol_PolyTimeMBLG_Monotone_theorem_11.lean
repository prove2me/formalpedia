-- Prove2me | solution 1 for PolyTimeMBLG.Monotone.theorem_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:39:27.959062+00:00
-- url     : https://prove2.me/submissions/87ca6042-3e31-4b90-a9e1-cf7842bbdc19

import Theorems.hex_45.hex_93.Thm_PolyTimeMBLG_Monotone_family_hasExpSize
import Theorems.hex_fc.hex_44.Thm_PolyTimeMBLG_Monotone_Alg_gen_mistakes
import Theorems.hex_07.hex_67.Thm_PolyTimeMBLG_Monotone_Alg_gen_polytime

open PolyTimeMBLG.Monotone

theorem solution (p : Polynomial ℝ) :
    IsPolyTimeMBLGWith (monotoneFamily p) (fun n => ((n : ℝ) + 1) * p.eval (n : ℝ)) :=
  ⟨family_hasExpSize p, Alg.gen, Alg.gen_polytime, Alg.gen_mistakes p⟩
