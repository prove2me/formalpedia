-- Prove2me | solution 1 for iSup_nonzero_of_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:16:00.503975+00:00
-- url     : https://prove2.me/submissions/2ff36522-20eb-4ea3-855b-070f5da4c9b4

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic

set_option autoImplicit false

theorem _root_.solution {f : ℝ → ENNReal} (hf_nonzero : f ≠ 0) : iSup f ≠ 0 := by
  intro h
  apply hf_nonzero
  ext x
  simpa using le_iSup f x |>.trans_eq h
