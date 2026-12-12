-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm17_wf4_qvec_matrix_det_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:22:31.407914+00:00
-- url     : https://prove2.me/submissions/ccb2d582-0501-469c-90f2-ac5b4a14fa6b

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (al be : Int) :
    let q11 := 12 * al ^ 2 * be ^ 2 + 16 * al ^ 2 * be + 23 * al * be + 16 * al + 7
    let q22 := 4 * (-(3 * al ^ 2 * be - 7 * al * be ^ 2 - 5 * al * be + 3 * al - 9 * be - 5))
    let q12sq := 32 * al * (2 * al * be ^ 2 + 2 * al * be + 3 * be + 2) ^ 2
    q11 * q22 - q12sq = 4 * (al * be + 1) * wf4VecDetNum al be := by
  dsimp only
  unfold wf4VecDetNum
  grind
