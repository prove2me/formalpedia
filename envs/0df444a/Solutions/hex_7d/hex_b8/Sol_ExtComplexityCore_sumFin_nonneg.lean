-- Prove2me | solution 1 for ExtComplexityCore.sumFin_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:38:54.216998+00:00
-- url     : https://prove2.me/submissions/5b9d31a3-e3a5-43d9-ba57-78584e05fa0d

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT

open ExtComplexityCore

theorem solution {r : Nat} (f : Fin r → Int) (h : ∀ k, 0 ≤ f k) : 0 ≤ sumFin f := by
  induction r with
  | zero => unfold sumFin; omega
  | succ r ih =>
    unfold sumFin
    have h1 := ih (fun k => f k.castSucc) (fun k => h k.castSucc)
    have h2 := h (Fin.last r)
    omega
