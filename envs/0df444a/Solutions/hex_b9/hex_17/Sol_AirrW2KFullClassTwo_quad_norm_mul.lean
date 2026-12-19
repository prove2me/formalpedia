-- Prove2me | solution 1 for AirrW2KFullClassTwo.quad_norm_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:54:26.881366+00:00
-- url     : https://prove2.me/submissions/128c0039-2f33-4845-b82a-77fb688b3b97

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_99.hex_44.Def_AirrW2KFullClassTwo

open AirrW2KFullClassTwo

theorem solution {c1 c0 : Int} (x y : QuadInt c1 c0) :
    qNorm (qMul x y) = qNorm x * qNorm y := by
  unfold qNorm qMul
  dsimp only
  ring
