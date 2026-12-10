-- Prove2me | solution 2 for LgtRecoverabilityWilsonV2.jrsww_neglogF_cmi_envelope_order
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:01:00.901996+00:00
-- url     : https://prove2.me/submissions/6ef4cb5f-0bac-4cd6-aff7-4cbc588dc4dc

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem solution (Erec I : Int) (h0 : 0 ≤ Erec) (h1 : Erec ≤ I) :
    0 ≤ I ∧ 0 ≤ I - Erec := by
  omega
