-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopCoeAddLeCoeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:42:04.149725+00:00
-- url     : https://prove2.me/submissions/a8778a3d-ac94-4069-87be-2b027930a3f2

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) (h : a ≤ b) : ((a + c : NNReal) : WithTop NNReal) ≤ ((b + c : NNReal) : WithTop NNReal) := by
  have hadd : a + c ≤ b + c := by gcongr
  exact_mod_cast hadd
