-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P99.similar_channels_have_similar_dilations
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:05:59.707905+00:00
-- url     : https://prove2.me/submissions/81a306db-1fd1-49c7-a888-757cba7bf9ee
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99
import Theorems.hex_62.hex_35.Thm_QAlgorithms_Papers_Independent_Intake100_P99_similar_channels_d_eq_one
import Theorems.hex_35.hex_02.Thm_QAlgorithms_Papers_Independent_Intake100_P99_similar_channels_d_ge_two

noncomputable section

open scoped Matrix ComplexConjugate BigOperators

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P69 (diamond)
open QAlgorithms.Papers.Independent.Dependency50.P48 (IsDilation receiver)

theorem solution
    (d t : ℕ) (hd : 0 < d) (ht : 0 < t)
    (E0 E1 : Superop (Fin d) (Fin t))
    (hE0 : IsChannel E0) (hE1 : IsChannel E1)
    (epsilon : ℝ) (hclose : diamond (E0 - E1) < epsilon) :
    ∃ U0 U1 : Matrix (Fin t × Fin (d * t)) (Fin d) ℂ,
      IsDilation U0 ∧ receiver U0 = E0 ∧
      IsDilation U1 ∧ receiver U1 = E1 ∧
      specNorm (U0 - U1) ^ 2 < (d : ℝ) * epsilon := by
  by_cases h1 : d = 1
  · subst d
    simpa using QAlgorithms.Papers.Independent.Intake100.P99.similar_channels_d_eq_one
      t ht E0 E1 hE0 hE1 epsilon hclose
  · have hd2 : 2 ≤ d := by omega
    exact QAlgorithms.Papers.Independent.Intake100.P99.similar_channels_d_ge_two
      d t hd2 ht E0 E1 hE0 hE1 epsilon hclose

end
