-- Prove2me | solution 1 for LgtRecoverabilityWilsonV2.jrsww_neglogF_cmi_envelope_order
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:56:22.251664+00:00
-- url     : https://prove2.me/submissions/b37b92e5-2e1c-456c-b5d8-67f4704db21f

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2
theorem solution (Erec I : Int) (h0 : 0 ≤ Erec) (h1 : Erec ≤ I) :
    0 ≤ I ∧ 0 ≤ I - Erec := by omega
