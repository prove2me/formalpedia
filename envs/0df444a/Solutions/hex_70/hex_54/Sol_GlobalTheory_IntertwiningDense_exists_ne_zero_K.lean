-- Prove2me | solution 1 for GlobalTheory.IntertwiningDense.exists_ne_zero_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:19:01.115047+00:00
-- url     : https://prove2.me/submissions/4ec50284-5401-4bc7-82d7-4a62de969d86

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_7c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedKFiniteRestrictionStatement
import Definitions.hex_70.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedIntertwiningIntegralNonzero
import Theorems.hex_fb.hex_9b.Thm_GlobalTheory_T_induced_k_finite_restriction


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
open GlobalTheory GlobalTheory.IntertwiningDense
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.IntertwiningDense
theorem _root_.solution {D : Datum ε} {h : UJ ε → D.V} (hh : h ∈ D.oppFns) (hk : IsKFinFun h) (h0 : h ≠ 0) :
    ∃ k ∈ KG ε, h k ≠ 0 :=
  (GlobalTheory.T.induced_k_finite_restriction n ε (oppDatum D) h hh hk).2.2 h0
end GlobalTheory.IntertwiningDense
