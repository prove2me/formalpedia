-- Prove2me | solution 2 for Formalism.HermitianLatticesTheory.exampleZ_mem_locP
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:50:51.136283+00:00
-- url     : https://prove2.me/submissions/d3f242b9-e2e2-4b86-a008-8c98f680ed68

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_59.hex_94.Def_Formalism_HermitianLattices_HermitianLatticesProofs_ExampleZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HermitianLatticesTheory
theorem solution (p : Ideal ℤ) [p.IsPrime] (L : Submodule ℤ ℚ) (x : ℚ) :
    x ∈ localization₂ p L ↔ ∃ s : ℤ, s ∉ p ∧ (s : ℚ) * x ∈ L := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
