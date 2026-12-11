-- Prove2me | solution 2 for LrsStructureRecovery.T14_gabidulin_c01_c02_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:25:22.974204+00:00
-- url     : https://prove2.me/submissions/74119857-2ea5-4d33-a2e5-9c241bd5da00

import Definitions.hex_ec.hex_be.Def_LrsStructureRecoveryCert_82EB3N

open LrsStructureRecovery

theorem solution :
    (min 6 (2 * 2) - (2 + 1) = 1 ∧ min 6 (3 * 2) - (2 + 2) = 2) ∧
    (min 6 (2 * 3) - (3 + 1) = 2 ∧ min 6 (3 * 3) - (3 + 2) = 1) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
