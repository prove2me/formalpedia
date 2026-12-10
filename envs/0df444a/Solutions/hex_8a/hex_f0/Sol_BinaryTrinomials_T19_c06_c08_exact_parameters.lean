-- Prove2me | solution 1 for BinaryTrinomials.T19_c06_c08_exact_parameters
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:53:15.217808+00:00
-- url     : https://prove2.me/submissions/c1b10630-606c-4e09-986d-8f13bf80f864

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution :
    m_deg 6 = 1366 ∧ M_mod 6 = 4099 ∧
    m_deg 8 = 21846 ∧ M_mod 8 = 65539 ∧
    m_deg 9 = 87382 ∧ M_mod 9 = 262147 := by
  decide +kernel
