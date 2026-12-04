-- Prove2me | solution 1 for GlobalTheory.KTypeHighest.not_cdom_add_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:59:44.490676+00:00
-- url     : https://prove2.me/submissions/e285fe6c-9304-4c58-b1b7-6d4f5111bd62

import Mathlib
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_53.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStableSubspaceHasWeightVectorStatement
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteTorusWeightsFiniteDimensionalSubspaceStatement
import Definitions.hex_38.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactSpanHighestWeightLineStatement
import Definitions.hex_d8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKEquivariantGraphGoursatStatement
import Definitions.hex_3d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactIrreducibleHasHighestWeightAndIso
import Theorems.hex_4c.hex_c0.Thm_GlobalTheory_KTypeHighest_idxSum_sub
import Theorems.hex_4e.hex_ac.Thm_GlobalTheory_KTypeHighest_idxSum_zero
import Theorems.hex_4b.hex_8b.Thm_GlobalTheory_KTypeHighest_idxSum_root
import Theorems.hex_9a.hex_46.Thm_GlobalTheory_KTypeHighest_idxSum_nonpos_of_cdom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.KTypeHighest
variable {n : ℕ}
namespace GlobalTheory.KTypeHighest
theorem _root_.solution (ε : Fin n → Bool) (Λ : Fin n → ℝ) {a b : Fin n} (hab : a < b) :
    ¬ Formalism.MainNotions.S.CDom ε (Λ + Formalism.REAL.root a b) Λ := by
  intro h
  have h1 := idxSum_nonpos_of_cdom h
  rw [show Λ - (Λ + Formalism.REAL.root a b) = 0 - Formalism.REAL.root a b by abel, idxSum_sub, idxSum_root,
    idxSum_zero] at h1
  have : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
  linarith
end GlobalTheory.KTypeHighest
