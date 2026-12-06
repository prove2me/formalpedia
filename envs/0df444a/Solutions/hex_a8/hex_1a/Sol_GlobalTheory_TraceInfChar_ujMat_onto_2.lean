-- Prove2me | solution 2 for GlobalTheory.TraceInfChar.ujMat_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:26:24.862202+00:00
-- url     : https://prove2.me/submissions/2883a0e1-eb9e-4136-a80e-90f1c3e3a3b5

import Mathlib
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConsequencesOfDsClass
import Definitions.hex_1e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientTraceVanishesStatement
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientTraceInfinitesimal
import Theorems.hex_96.hex_48.Thm_GlobalTheory_RealIwasawa_exists_uMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep IsUnitEquiv)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TraceInfChar
namespace GlobalTheory.TraceInfChar
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} : ∀ x ∈ UJset ε, ∃ g, ujMat ε g = x := fun x hx => by
  obtain ⟨g, hg, -⟩ := GlobalTheory.RealIwasawa.exists_uMat x hx
  exact ⟨g, hg⟩
end GlobalTheory.TraceInfChar
