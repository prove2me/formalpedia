-- Prove2me | solution 1 for Noncomputability.noncomputability_promised
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:11:46.200978+00:00
-- url     : https://prove2.me/submissions/524fd22e-a4c9-4e1d-ad47-b4f41413eb1f

import Definitions.hex_8f.hex_e2.Def_NCReduction
import Definitions.hex_e2.hex_6b.Def_NCModel
import Theorems.hex_57.hex_89.Thm_Noncomputability_hard_tests
import Theorems.hex_1c.hex_0c.Thm_Noncomputability_entropy_construction
import Theorems.hex_b6.hex_63.Thm_Noncomputability_sharing_construction



open Noncomputability
open Asymptotics Filter

theorem solution (δ : ℚ) (hd : 0 < δ)
    (e : ℕ → ℝ) (hn : ∀ d, 0 ≤ e d)
    (hc : Effective e) (ho : e =o[atTop] sqrtLogScale) :
    ¬Estimable Channel.Q e (CloseRates δ) ∧
    ¬Estimable Channel.P e (CloseRates δ) ∧
    ¬Estimable Channel.C e (CloseRates δ) :=
  (from_constructions hard_tests entropy_construction sharing_construction).2 δ hd e hc ho
