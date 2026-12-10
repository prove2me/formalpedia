-- Prove2me | solution 1 for BinaryTrinomials.T17_c01_c03_exact_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:53:14.291003+00:00
-- url     : https://prove2.me/submissions/75733429-1965-4726-90a0-2164ac978556

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution :
    m_deg 1 = 2 ∧ M_mod 1 = 7 ∧ Nat.lcm 3 6 = 6 ∧
    m_deg 2 = 6 ∧ M_mod 2 = 19 ∧
    m_deg 3 = 22 ∧ M_mod 3 = 67 := by
  decide +kernel
