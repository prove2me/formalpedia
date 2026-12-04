-- Prove2me | solution 1 for GlobalTheory.Published.harishChandraAnalyticity_of_admissible_of_analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:07:12.642565+00:00
-- url     : https://prove2.me/submissions/59370f31-f825-49f8-beb6-9e068af9884a

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleUnitaryAdmissible
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteCoefficientsAnalytic
import Definitions.hex_0e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryKFiniteStatement
import Definitions.hex_8b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviSubmoduleDenseStatement
import Definitions.hex_60.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraAnalyticity
import Theorems.hex_fc.hex_26.Thm_GlobalTheory_T_admissible_unitary_K_finite
import Theorems.hex_c8.hex_b9.Thm_GlobalTheory_T_levi_submodule_dense


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution :
    GlobalTheory.Published.IrreducibleUnitaryAdmissible → GlobalTheory.Published.KFiniteCoefficientsAnalytic →
      GlobalTheory.Published.HarishChandraAnalyticity :=
  fun hadm han =>
    ⟨fun n ε H _ _ _ π hπ v w hv _ => GlobalTheory.T.admissible_unitary_K_finite.2 han n ε H π hπ v w hv, GlobalTheory.T.levi_submodule_dense hadm han⟩
end GlobalTheory.Published
