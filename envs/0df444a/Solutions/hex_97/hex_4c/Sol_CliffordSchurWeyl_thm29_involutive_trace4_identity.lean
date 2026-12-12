-- Prove2me | solution 1 for CliffordSchurWeyl.thm29_involutive_trace4_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:34:38.187885+00:00
-- url     : https://prove2.me/submissions/a4aa3c7a-72ab-41c5-8782-eaf723a7e6c5

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem solution (S J1 J2 Qrk Qiso : Int) :
    J1 + 6 * J2 + (S - J1 - 2 * J2) + 8 * Qrk + 24 * Qiso =
    S + 4 * (J2 + 2 * Qrk + 6 * Qiso) := by
  omega
