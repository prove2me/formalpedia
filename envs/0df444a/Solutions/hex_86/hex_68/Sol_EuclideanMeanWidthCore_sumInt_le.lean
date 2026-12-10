-- Prove2me | solution 1 for EuclideanMeanWidthCore.sumInt_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:55:32.249038+00:00
-- url     : https://prove2.me/submissions/494c58fd-fbe7-4c80-8001-a4d8fbbd9108

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T
import Theorems.hex_57.hex_80.Thm_EuclideanMeanWidthCore_sumInt_nonneg
import Theorems.hex_68.hex_55.Thm_EuclideanMeanWidthCore_sumInt_sub

open EuclideanMeanWidthCore

theorem solution (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    sumInt n f ≤ sumInt n g := by
  have hdiff : 0 ≤ sumInt n (fun i => g i - f i) := sumInt_nonneg n _ (fun i => by have := h i; omega)
  rw [sumInt_sub] at hdiff
  omega
