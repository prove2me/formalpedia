-- Prove2me | solution 2 for P2M_GlobalTheory_IndCap_epow_eq_pow__4fd022de6377
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T11:56:55.804661+00:00
-- url     : https://prove2.me/submissions/8a06326d-93d3-4143-9fc7-f31d88ba3b47

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightFunctionalCharacterStatement
import Definitions.hex_d8.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CapelliOfGelfandStatement
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectorsStatement
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_82.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedModuleNontrivialStatement
import Definitions.hex_36.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CommonKernelCommutingNilpotentStatement
import Definitions.hex_7b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalInvariantSubspaceStatement
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairChangeOfBasisStatement
import Definitions.hex_1f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairInFirstFlagSpaceStatement
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorusStatement
import Definitions.hex_cc.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStableSubspaceExponentFunctionalStatement
import Definitions.hex_2a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitesimalCharacterDifference
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_5e.hex_76.Thm_GlobalTheory_PhiEigenfun_epow_eq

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
open PI.DSInfCharCap (actU Egl)
noncomputable section
open GlobalTheory GlobalTheory.IndCap
theorem _root_.solution {B : Type} [Ring B] {n : ℕ} (E : Fin n → Fin n → B) (m : ℕ) (a b : Fin n) :
    epow E m a b = (Matrix.of E ^ m) a b := by
  first
  | exact (GlobalTheory.PhiEigenfun.epow_eq E m a b)
  | (intros; exact (GlobalTheory.PhiEigenfun.epow_eq E m a b))
  | (apply GlobalTheory.PhiEigenfun.epow_eq <;> first | assumption | infer_instance)
