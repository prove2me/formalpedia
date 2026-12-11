-- Prove2me | solution 2 for BinaryTrinomials.T17_c01_c03_exact_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:14:33.379704+00:00
-- url     : https://prove2.me/submissions/0d411177-e2c6-465f-a489-f3090fea12d4

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution :
    m_deg 1 = 2 ∧ M_mod 1 = 7 ∧ Nat.lcm 3 6 = 6 ∧
    m_deg 2 = 6 ∧ M_mod 2 = 19 ∧
    m_deg 3 = 22 ∧ M_mod 3 = 67 := by
  decide
