-- Prove2me | solution 1 for DelegatedMenuCore.knapsack_and_section4_margins
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:01:07.820578+00:00
-- url     : https://prove2.me/submissions/48e5a36a-fc06-4fc4-8717-37944782c375

import Definitions.hex_21.hex_23.Def_DelegatedMenuCore_8D6VHG

open DelegatedMenuCore

theorem solution (S : Int) (hS : 1 ≤ S) :
    ((29 * 100000) * S < (48105 * 70) * S ∧
     (48105 * 61) * S < (30 * 100000) * S ∧
     (30 * 1011) * S < (500 * 61) * S ∧
     (500 * 10110) * S < (5011 * 1011) * S ∧
     (5011 * 2) * S < (1 * 10110) * S) ∧
    (0 < 168034 * S ∧ (1874 * 8) * S < (15 * 1000) * S) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega, by omega⟩
