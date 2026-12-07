-- Prove2me | solution 2 for GlobalTheory.CsdFromConj.toUnits_PhiK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:03.636487+00:00
-- url     : https://prove2.me/submissions/fe91060e-31ab-4364-8b56-f63aa8eaebe8

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_b6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsConjSelfDualOfInvTransposeIsoCmConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.CsdFromConj
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}
theorem solution : Unitary.toUnits (PhiK L a) = PhiU a (Cinf L) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
