-- Prove2me | solution 1 for ENNReal.rpow_iSup
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:04:13.688561+00:00
-- url     : https://prove2.me/submissions/14f083eb-f7a6-4ff2-89f3-858deee49c39

import Definitions.hex_eb.hex_18.Def_SourceProof_c8a4cba9ba203033e68616b0
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

open ENNReal

theorem solution {ι : Type*} (f : ι → ℝ≥0∞) {x : ℝ} (hx : 0 < x) :
    (⨆ i, f i) ^ x = ⨆ i, (f i) ^ x := by
  first
  | exact Prove2MeSourceProof.h_c8a4cba9ba203033e68616b0
  | apply Prove2MeSourceProof.h_c8a4cba9ba203033e68616b0 <;> assumption
