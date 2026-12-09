-- Prove2me | solution 1 for Projective2DesignKyFan.uniform_weight_coeff_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:30:19.309674+00:00
-- url     : https://prove2.me/submissions/38682adf-120b-44e3-bdcc-2e2d9d797cd2

import Definitions.hex_8c.hex_4e.Def_Projective2DesignKyFanCore_96ZRHP

open Projective2DesignKyFan

theorem solution (beta k : Int)
    (_hbeta : beta = 1 ∨ beta = 2 ∨ beta = 4) (_hk : 2 ≤ k) :
    (beta = 1 ∧ k = 2 → 4 * k * k > (k + 2) * (3 - k) * (3 - k)) ∧
    ((beta = 1 ∧ 3 ≤ k) ∨ beta = 2 ∨ beta = 4 → beta * (k - 1) - 2 ≥ 0) := by
  refine ⟨?_, ?_⟩
  · intro ⟨_, hk2⟩; subst hk2; omega
  · intro h
    rcases h with ⟨hb1, hk3⟩ | hb2 | hb4
    · subst hb1; omega
    · subst hb2; omega
    · subst hb4; omega
