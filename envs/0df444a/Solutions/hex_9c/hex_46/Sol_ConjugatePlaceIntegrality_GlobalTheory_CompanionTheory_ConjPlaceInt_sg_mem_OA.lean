-- Prove2me | solution 1 for ConjugatePlaceIntegrality.GlobalTheory.CompanionTheory.ConjPlaceInt.sg_mem_OA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:37:58.004518+00:00
-- url     : https://prove2.me/submissions/67889ac8-44df-4a1b-96e4-62a81af9b43b

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_cc.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemGLintOfEntries
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_57.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjPlaceIntegerMem
import Theorems.hex_2d.hex_d5.Thm_Formalism_UG_P_csDual_sig_mem
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ConjugatePlaceIntegrality
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open ConjugatePlaceIntegrality.GlobalTheory ConjugatePlaceIntegrality.GlobalTheory.CompanionTheory ConjugatePlaceIntegrality.GlobalTheory.CompanionTheory.ConjPlaceInt
variable {D : D7}
namespace ConjugatePlaceIntegrality.GlobalTheory.CompanionTheory.ConjPlaceInt
theorem _root_.solution {x : GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices.Ef D} (hx : x ∈ OA D) : sg D x ∈ OA D :=
  Formalism.UG.P.csDual_sig_mem D.sp.cm.sig hx
end ConjugatePlaceIntegrality.GlobalTheory.CompanionTheory.ConjPlaceInt
