-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.closure_sum_subset_Icc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:27:30.35739+00:00
-- url     : https://prove2.me/submissions/27440dc2-b9fe-456f-8a30-80c421b96f9d

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Theorems.hex_ca.hex_a4.Thm_Prove2MeUpperLowerLurothInterval_upperDigitSet_subset_Icc
import Theorems.hex_b2.hex_f2.Thm_Prove2MeUpperLowerLurothInterval_closure_lowerDigitSet_subset_Icc

open Prove2MeUpperLowerLurothInterval

theorem solution (k : ℕ) (hk : 3 ≤ k) :
    setSum (upperDigitSet k) (closure (lowerDigitSet k)) ⊆ Set.Icc (diameter k) (1 + diameter k) := by
  rintro z ⟨x, hx, y, hy, rfl⟩
  have hk2 : 2 ≤ k := by omega
  have h1 := upperDigitSet_subset_Icc k hk2 hx
  have h2 := closure_lowerDigitSet_subset_Icc k hk2 hy
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
