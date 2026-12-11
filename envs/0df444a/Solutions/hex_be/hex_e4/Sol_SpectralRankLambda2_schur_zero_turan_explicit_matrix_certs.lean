-- Prove2me | solution 1 for SpectralRankLambda2.schur_zero_turan_explicit_matrix_certs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:14:43.821782+00:00
-- url     : https://prove2.me/submissions/198b5106-78ad-4629-b643-ba6b07c7b3aa

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35

open SpectralRankLambda2

theorem solution :
    checkEvenTuran 2 17 = true ∧
    checkOddTuran 2 10 = true ∧
    checkEvenTuran 3 17 = true ∧
    checkOddTuran 3 10 = true ∧
    checkEvenTuran 4 17 = true ∧
    checkOddTuran 4 10 = true ∧
    checkEvenTuran 5 17 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
