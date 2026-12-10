-- Prove2me | solution 1 for AirrF40EseCriticalDimension.odd_critical_dimension_phase_transition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:48:34.506469+00:00
-- url     : https://prove2.me/submissions/c402e770-3bbb-458a-b3ad-6a4c14c8af67

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem solution (m : Nat) (hm : m ≥ 2) :
    (2 * (m - 1) > m + 2 ↔ m ≥ 5) ∧ (2 * (m - 1) = m + 2 ↔ m = 4) :=
  ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩⟩
