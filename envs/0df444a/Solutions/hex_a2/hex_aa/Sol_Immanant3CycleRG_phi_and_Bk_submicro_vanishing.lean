-- Prove2me | solution 1 for Immanant3CycleRG.phi_and_Bk_submicro_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:00:12.305047+00:00
-- url     : https://prove2.me/submissions/96b721a9-7c0e-499d-913f-716b42d236fb

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (q m2 r : Int) (hq : 1 ≤ q) (hm2 : 2 * q ≤ m2) (hr : 1 ≤ r) :
    4 ≤ 3 * m2 - 2 * (m2 - q) ∧ 2 ≤ 3 * (2 * r) - 2 * (2 * r) := by
  exact ⟨by omega, by omega⟩
