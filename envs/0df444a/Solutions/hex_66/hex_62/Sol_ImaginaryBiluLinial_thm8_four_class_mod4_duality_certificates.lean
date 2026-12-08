-- Prove2me | solution 1 for ImaginaryBiluLinial.thm8_four_class_mod4_duality_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T18:37:18.376563+00:00
-- url     : https://prove2.me/submissions/101522bd-537f-46a6-9335-31c9f181eeb6

import Definitions.hex_84.hex_ee.Def_ImaginaryBiluLinialCore_8HTT8B

open ImaginaryBiluLinial ImaginaryBiluLinial.ZGauss ImaginaryBiluLinial.SkewAlg

theorem solution :
    (3 < 4) ∧ (3 < 5) ∧ (5 < 8) ∧ (5 < 7) ∧ (7 < 12) ∧ (7 < 16) ∧ (7 < 20) ∧ (7 < 24) := by
  decide
