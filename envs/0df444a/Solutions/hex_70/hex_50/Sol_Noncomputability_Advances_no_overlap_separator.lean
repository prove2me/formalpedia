-- Prove2me | solution 1 for Noncomputability.Advances.no_overlap_separator
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:16:02.898717+00:00
-- url     : https://prove2.me/submissions/06205dc6-9eea-40d6-9da0-318eb2a581d4

import Definitions.hex_66.hex_80.Def_NCInterfaces
import Theorems.hex_15.hex_d6.Thm_Noncomputability_Advances_separation_from_constructions
import Theorems.hex_57.hex_89.Thm_Noncomputability_hard_tests
import Theorems.hex_1c.hex_0c.Thm_Noncomputability_entropy_construction



open Noncomputability Noncomputability.Advances

theorem solution : ¬ SeparatesOverlap :=
  Noncomputability.Advances.separation_from_constructions hard_tests entropy_construction
