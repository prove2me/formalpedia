-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.arrivalCoefficientNormalizes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:11:22.709619+00:00
-- url     : https://prove2.me/submissions/0979b191-9ecb-4eb4-a633-2f6efc79912a

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution (r θ b Z w : ℝ) (hr : 0 < r) (hθ : 0 < θ)
    (hg : 0 < θ*Z-r*w) :
    let A := r/(θ*(θ*Z-r*w))
    r * (A*(r⁻¹ - Real.exp (-θ*b)*Z/r + w*Real.exp (-θ*b)/θ) +
        Real.exp (-θ*b)/θ^2) = A := by
  dsimp only
  field_simp [hr.ne',hθ.ne',hg.ne']
  ring
