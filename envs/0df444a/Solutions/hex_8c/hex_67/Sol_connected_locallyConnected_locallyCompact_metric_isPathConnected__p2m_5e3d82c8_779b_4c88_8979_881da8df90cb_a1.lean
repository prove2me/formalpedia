-- Prove2me | solution 1 for connected_locallyConnected_locallyCompact_metric_isPathConnected__p2m_5e3d82c8_779b_4c88_8979_881da8df90cb_a1
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-30T04:52:57.392681+00:00
-- url     : https://prove2.me/submissions/f63d68d8-5359-417b-8809-cd5000522859

import Mathlib
import Theorems.hex_24.hex_43.Thm_locallyCompact_locallyConnected_metric_isLocallyPathConnected__p2m_8c678e95_a70a_4b1e_89ec_740d7b945156_a1

theorem solution {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] [ConnectedSpace X] : PathConnectedSpace X := by
  letI : LocallyPathConnectedSpace X :=
    locallyCompact_locallyConnected_metric_isLocallyPathConnected__p2m_8c678e95_a70a_4b1e_89ec_740d7b945156_a1
  exact PathConnectedSpace.of_locallyPathConnectedSpace