-- Prove2me | solution 1 for Noncomputability.Advances.blocklength
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:15:22.820469+00:00
-- url     : https://prove2.me/submissions/335c13d1-9c91-48bd-9dd6-2f02e9da2520

import Definitions.hex_e2.hex_6b.Def_NCModel
import Theorems.hex_14.hex_a9.Thm_Noncomputability_Advances_blocklength_from_constructions
import Theorems.hex_57.hex_89.Thm_Noncomputability_hard_tests
import Theorems.hex_1c.hex_0c.Thm_Noncomputability_entropy_construction
import Theorems.hex_b6.hex_63.Thm_Noncomputability_sharing_construction



open Noncomputability

theorem solution (δ : ℚ) (hd : 0 < δ) (K : ℝ) (hk : 0 < K)
    (L : MatrixCode →. ℕ) (hr : Partrec L)
    (ht : ∀ s T, Encodes s T → CloseRates δ T → ∃ l ∈ L s, 0 < l) :
    ∃ s T l, Encodes s T ∧ CloseRates δ T ∧ l ∈ L s ∧ 0 < l ∧
      ∀ j : ℕ, j < l → K < T.Q - T.c j ∧
        K < T.Q - T.q j ∧ K < T.P - T.p j ∧ K < T.C - T.c j :=
  Noncomputability.Advances.blocklength_from_constructions hard_tests entropy_construction sharing_construction δ hd K hk L hr ht
