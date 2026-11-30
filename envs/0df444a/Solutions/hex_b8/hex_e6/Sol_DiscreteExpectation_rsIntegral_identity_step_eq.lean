-- Prove2me | solution 1 for DiscreteExpectation.rsIntegral_identity_step_eq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-17T05:33:50.281473+00:00
-- url     : https://prove2.me/submissions/5dde2c2c-6da9-44b2-8e89-a6e7d47666c3

import Definitions.hex_09.hex_9e.Def_ProbabilityTheory_chapter_01_def_1_2_F000
import Definitions.hex_d9.hex_38.Def_ProbabilityTheory_chapter_01_def_1_3_F001
import Definitions.hex_49.hex_dd.Def_ProbabilityTheory_chapter_01_thm_1_3_F001
import Mathlib.Tactic
import Definitions.hex_4b.hex_a3.Def_ProbabilityTheory_chapter_01_def_1_3_F003
import Theorems.hex_34.hex_10.Thm_DiscreteExpectation_sum_bound_helper
import Theorems.hex_9a.hex_d1.Thm_taggedCommonLimit_unique
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open DiscreteExpectation
open scoped BigOperators Pointwise
noncomputable section

theorem solution {c a b : ℝ} (ha : a < c) (hb : c < b)
    (h : RSIntegrable (fun x => x) (stepIndicator c) a b) :
    rsIntegral (fun x => x) (stepIndicator c) a b h = c := by
  exact taggedCommonLimit_unique
    (rsIntegral_spec h)
    (taggedCommonLimit_identity_step ha hb)
