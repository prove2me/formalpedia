-- Prove2me | solution 1 for GlobalTheory.FunObj.openBdd_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T19:07:12.286611+00:00
-- url     : https://prove2.me/submissions/3891da07-e0ff-422e-9512-e8aaac7eb413

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_92.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFinClAndGamOrd
import Definitions.hex_8c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenComapProdLev
import Definitions.hex_1f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymPrOpenBounded
import Definitions.hex_9b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactEntriesBd
import Definitions.hex_2e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnePowNotMemHeightOneAsIdeal
import Definitions.hex_45.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousReGLSymm
import Theorems.hex_e3.hex_c5.Thm_GlobalTheory_FunObj_openBdd_conjLevel
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_a6.hex_af.Thm_GlobalTheory_FunObj_SymImageC_symPr_open_bounded
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_36.hex_ce.Thm_GlobalTheory_RepsObj_repsAt
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable (W : G.Weil) {U : Set T} (S : GridChoice W U) (t : T) (Φ : G.Datum)
namespace GlobalTheory.FunObj
theorem _root_.solution (β : CosFam G t) (w : locPl G t) (j : ℕ) (h0 : 0 < j) (hj : j < D.R.m) :
    OpenBdd ((S.term t Φ β w).pr j h0 hj) := by
  obtain ⟨ho, hb⟩ := openBdd_conjLevel t w.1 ((repsAt G t w).elt (β w)) h0 hj
  exact SymImageC.symPr_open_bounded _ ho hb
end GlobalTheory.FunObj
