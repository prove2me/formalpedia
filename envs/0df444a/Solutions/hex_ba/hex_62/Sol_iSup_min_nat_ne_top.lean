-- Prove2me | solution 1 for iSup_min_nat_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:16:03.643012+00:00
-- url     : https://prove2.me/submissions/e22441bc-b8ca-4fc4-b0d6-be9d55a95ea5

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Definitions.hex_a7.hex_50.Def_Isoperimetric_Basic

set_option autoImplicit false

theorem _root_.solution {ι : Sort*} (n : ℕ) (f : ι → ENNReal) :
    iSup (fun x ↦ min (f x) n) ≠ ⊤ := by
  apply ne_of_lt
  rw [iSup_lt_iff]
  use n
  exact ⟨ENNReal.natCast_lt_top n, fun x ↦ min_le_right (f x) ↑n⟩
