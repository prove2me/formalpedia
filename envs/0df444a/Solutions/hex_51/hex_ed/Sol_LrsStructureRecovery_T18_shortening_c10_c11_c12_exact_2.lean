-- Prove2me | solution 2 for LrsStructureRecovery.T18_shortening_c10_c11_c12_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:26:13.818767+00:00
-- url     : https://prove2.me/submissions/a28d7b48-d19c-4255-b41c-e7d6800fdf34

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution :
    (3 + 1 + 1 = 5 ∧ 5 < 2 * 3) ∧
    (2 + 1 + 0 = 3 ∧ 3 < 2 * 2) ∧
    (4 + 1 + 2 = 7 ∧ 7 < 2 * 4) :=
  ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩⟩
