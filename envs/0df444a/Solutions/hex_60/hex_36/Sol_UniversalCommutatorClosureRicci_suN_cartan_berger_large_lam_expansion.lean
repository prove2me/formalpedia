-- Prove2me | solution 1 for UniversalCommutatorClosureRicci.suN_cartan_berger_large_lam_expansion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:31:58.169138+00:00
-- url     : https://prove2.me/submissions/86bd69bd-c413-4313-b550-cb7f91057dfc

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18

open UniversalCommutatorClosureRicci

theorem solution (N lam k : Int) :
    suNCartanBergerPoly N lam k =
      ((N + 2) * ((N + 2) - 2 * k)) * lam * lam
      + (4 * N * k * k - 6 * N * N * k + 2 * N * (N - 1) * (N + 2)) * lam
      + ((N - 1) * (N * N - 2 * N + 4) - 2 * N * (N - 1) * k) := by
  unfold suNCartanBergerPoly
  grind
