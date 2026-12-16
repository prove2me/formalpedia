-- Prove2me | solution 2 for QAlgorithms.Papers.Independent.Intake100.P99.similar_channels_have_similar_dilations
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:06:14.695216+00:00
-- url     : https://prove2.me/submissions/d2d27dd6-05cd-462b-91cb-24e05d85b24e

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_34.hex_f7.Def_QAlgorithms_Papers_Independent_Dependency50_P48
import Definitions.hex_64.hex_d8.Def_QAlgorithms_Papers_Independent_Information100_P69
import Theorems.hex_62.hex_35.Thm_QAlgorithms_Papers_Independent_Intake100_P99_similar_channels_d_eq_one
import Theorems.hex_35.hex_02.Thm_QAlgorithms_Papers_Independent_Intake100_P99_similar_channels_d_ge_two

set_option autoImplicit false

noncomputable section

open scoped Matrix ComplexConjugate BigOperators

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P69 (diamond)
open QAlgorithms.Papers.Independent.Dependency50.P48 (IsDilation receiver)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- GLLP Lemma 4 in full: a case split on whether the input dimension is one.
`d = 1` is the pure-state case, `d ≥ 2` goes through the Choi state of the
maximally entangled input. -/
theorem solution
    (d t : ℕ) (hd : 0 < d) (ht : 0 < t)
    (E0 E1 : Superop (Fin d) (Fin t))
    (hE0 : IsChannel E0) (hE1 : IsChannel E1)
    (epsilon : ℝ) (hclose : diamond (E0 - E1) < epsilon) :
    ∃ U0 U1 : Matrix (Fin t × Fin (d * t)) (Fin d) ℂ,
      IsDilation U0 ∧ receiver U0 = E0 ∧
      IsDilation U1 ∧ receiver U1 = E1 ∧
      specNorm (U0 - U1) ^ 2 < (d : ℝ) * epsilon := by
  rcases Nat.lt_or_ge d 2 with h | h
  · have hd1 : d = 1 := by omega
    subst hd1
    simpa using
      QAlgorithms.Papers.Independent.Intake100.P99.similar_channels_d_eq_one
        t ht E0 E1 hE0 hE1 epsilon hclose
  · exact QAlgorithms.Papers.Independent.Intake100.P99.similar_channels_d_ge_two
      d t h ht E0 E1 hE0 hE1 epsilon hclose

end
