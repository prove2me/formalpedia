-- Prove2me | solution 1 for Noncomputability.noncomputability
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:08:22.285491+00:00
-- url     : https://prove2.me/submissions/af645a84-fe32-42e3-9dfd-c132bf7ed622

import Definitions.hex_8f.hex_e2.Def_NCReduction
import Definitions.hex_e2.hex_6b.Def_NCModel
import Theorems.hex_57.hex_89.Thm_Noncomputability_hard_tests
import Theorems.hex_1c.hex_0c.Thm_Noncomputability_entropy_construction
import Theorems.hex_b6.hex_63.Thm_Noncomputability_sharing_construction



open Noncomputability
open Asymptotics Filter

theorem solution (e : ℕ → ℝ) (hn : ∀ d, 0 ≤ e d)
    (hc : Effective e) (ho : e =o[atTop] logScale) :
    ¬Estimable Channel.Q e AllChannels ∧
    ¬Estimable Channel.P e AllChannels ∧
    ¬Estimable Channel.C e AllChannels ∧
    ¬Estimable Channel.hInf e AllChannels :=
  (from_constructions hard_tests entropy_construction sharing_construction).1 e hc ho
