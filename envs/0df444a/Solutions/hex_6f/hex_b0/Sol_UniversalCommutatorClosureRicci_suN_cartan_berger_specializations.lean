-- Prove2me | solution 1 for UniversalCommutatorClosureRicci.suN_cartan_berger_specializations
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:31:25.132645+00:00
-- url     : https://prove2.me/submissions/8eb1e0e0-c305-4a6d-947b-8335329026dc

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18

open UniversalCommutatorClosureRicci

theorem solution (N lam k : Int) :
    (suNCartanBergerPoly N 0 k = -(N - 1) * (2 * N * k - (N * N - 2 * N + 4))) ∧
    (suNCartanBergerPoly N 1 k = (2 * k - 3 * N) * (2 * N * k - (N * N + 2))) ∧
    (suNCartanBergerPoly 2 lam k =
      4 * (2 * lam * k * k - (2 * lam * lam + 6 * lam + 1) * k + (2 * lam + 1) * (2 * lam + 1))) ∧
    (suNCartanBergerPoly 4 2 k = 4 * (8 * k * k - 66 * k + 117)) := by
  unfold suNCartanBergerPoly
  refine ⟨by grind, by grind, by grind, by grind⟩
