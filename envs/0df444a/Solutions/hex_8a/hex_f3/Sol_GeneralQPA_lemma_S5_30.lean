-- Prove2me | solution 1 for GeneralQPA.lemma_S5_30
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T10:17:46.010116+00:00
-- url     : https://prove2.me/submissions/aca4b8f1-9c91-4199-aedd-e9f356ccf22e

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

open GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

theorem solution : ¬ (∀ (M : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : B + M ≤ A),
    falling (A - B) M ≥ falling A M * (1 - M * B / A) ∧
      rising (A - B) M ≥ rising A M * (1 - M * B / (A + M - 1))) := by
  intro H
  have h := (H 2 3 (1 / 2) (by norm_num) (by norm_num) (by norm_num)).1
  simp only [GeneralQPA.falling, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_natCast] at h
  norm_num at h
