-- Prove2me | solution 2 for GlobalTheory.CechDR.dOne_eq_dOm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:12.974391+00:00
-- url     : https://prove2.me/submissions/32a8de0d-5a8d-4842-9a1f-455c181ffa36

import Mathlib
import Definitions.hex_3b.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CrystallineConnectionFormCoboundaryZero
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneFormMapEqKaehlerDifferentialMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open KaehlerDifferential
open GlobalTheory GlobalTheory.CechDR
variable (R B : Type) [CommRing R] [CommRing B] [Algebra R B]
variable {R B}
theorem solution (ω : Ω[B⁄R]) : dOne R B ω = dOm R B 1 ⟨ι1 ω, ι_mem ω⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
