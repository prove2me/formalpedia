-- Prove2me | solution 2 for GlobalTheory.SympBase.moeb_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:19:46.479245+00:00
-- url     : https://prove2.me/submissions/6ed585dc-38e9-42e3-817e-31c6a250ff57

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_9e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_PluriharmonicHolomorphic
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SympBase
variable {g : ℕ}
theorem solution (γ : Sp g) (τ : Matrix (Fin g) (Fin g) ℂ) :
    moeb γ τ = numer γ τ * (den γ τ)⁻¹ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
