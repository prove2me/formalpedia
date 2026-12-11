-- Prove2me | solution 1 for DephasingAugmentedBsm.thm26_wf4_classical_qtriv_11_mat2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:10:53.08661+00:00
-- url     : https://prove2.me/submissions/5d7ab800-c468-40a1-b836-e71eb9e330dd

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution :
    let Mcl11 : Mat2 := { a11 := 74, a12sq := 6 * 20 * 20, a22 := 88 }
    0 < Mcl11.tr ∧ Mcl11.det = 8 * wf4TrivClDetNum 1 1 ∧ 0 < Mcl11.det := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Mat2.tr; decide
  · unfold Mat2.det wf4TrivClDetNum; decide
  · unfold Mat2.det; decide
