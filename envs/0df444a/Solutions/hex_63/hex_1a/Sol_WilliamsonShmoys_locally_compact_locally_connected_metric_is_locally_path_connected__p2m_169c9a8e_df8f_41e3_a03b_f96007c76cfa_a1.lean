-- Prove2me | solution 1 for WilliamsonShmoys.locally_compact_locally_connected_metric_is_locally_path_connected__p2m_169c9a8e_df8f_41e3_a03b_f96007c76cfa_a1
-- status  : ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-30T04:24:47.42521+00:00
-- url     : https://prove2.me/submissions/508987e2-4083-4dc5-afc1-e61b7b3c190e

import Theorems.hex_c2.hex_a2.Thm_connected_open_set_is_path_connected_of_locally_compact_locally_connected_metric__p2m_631a9dc0_ee8f_456d_a56a_4e193f3d08f4_a1

set_option autoImplicit false

theorem solution {X : Type} [MetricSpace X] [LocallyCompactSpace X] [LocallyConnectedSpace X] :
    LocallyPathConnectedSpace X := by
  refine LocallyPathConnectedSpace.of_bases (fun x => LocallyConnectedSpace.open_connected_basis x) ?_
  intro x U hU
  exact connected_open_set_is_path_connected_of_locally_compact_locally_connected_metric__p2m_631a9dc0_ee8f_456d_a56a_4e193f3d08f4_a1 hU.1 hU.2.2