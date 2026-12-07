-- Prove2me | solution 2 for GlobalTheory.SympQ.pushQ_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:06:39.549524+00:00
-- url     : https://prove2.me/submissions/99b86b2e-d4a8-4943-b595-eab7130115bf

import Mathlib
import Definitions.hex_93.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_SepticCharacterInjective
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_36.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WpQTrivRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex
open GlobalTheory GlobalTheory.SympQ
variable {O : Type} [CommRing O] (N : NumD O)
theorem solution (M n : ℕ) (p : N.QT M) :
    pushQ N M n (QuotientGroup.mk p) = QuotientGroup.mk (pushRep N M n p) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
