-- Prove2me | solution 1 for GlobalTheory.T.fockSourceGlActionSymmetrised_opposite_signs
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:12:45.262921+00:00
-- url     : https://prove2.me/submissions/7f5b726b-1d84-4821-95cc-3cbdfbaa4649

import Mathlib
import Definitions.hex_81.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSourceGlActionSymmetrisedOppositeSigns
import Mathlib
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_f2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColDerApply
import Definitions.hex_33.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSourceGlActionSymmetrisedOppositeSignsStatement
import Theorems.hex_ed.hex_88.Thm_GlobalTheory_FockOpp_fockS_of_opposite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ {D : D7} {a b : ℕ} (τ : D.what₂.Tau) (ε : Fin a → Bool) (ε' : Fin b → Bool) (Y : Matrix (Fin a) (Fin a) ℂ),
    (∀ i j, ε' i ≠ ε j) →
    GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.fockS τ ε ε' Y = -(GlobalTheory.ColLie.colDer τ Y.transpose : Module.End ℂ (PolF D b a)) - (((b : ℂ) / 2) * Y.trace) • 1 := by
  first | exact @GlobalTheory.FockOpp.fockS_of_opposite | exact GlobalTheory.FockOpp.fockS_of_opposite | (intros; apply GlobalTheory.FockOpp.fockS_of_opposite <;> assumption)
