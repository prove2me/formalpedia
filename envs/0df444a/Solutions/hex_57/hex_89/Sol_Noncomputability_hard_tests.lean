-- Prove2me | solution 1 for Noncomputability.hard_tests
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:11:38.605491+00:00
-- url     : https://prove2.me/submissions/bd4b4e5a-5b3f-4b0e-9be5-73b3e8b147b8

import Definitions.hex_cf.hex_b2.Def_NCSofic
import Definitions.hex_e2.hex_6b.Def_NCModel
import Theorems.hex_58.hex_c7.Thm_Noncomputability_Sofic_sofic_hardness



open Noncomputability

theorem solution : HardTests :=
  Sofic.hard_tests_of_sofic Sofic.sofic_hardness
