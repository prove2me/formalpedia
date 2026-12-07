-- Prove2me | solution 2 for GlobalTheory.WachTensor.unitSumTensorDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:06:48.474037+00:00
-- url     : https://prove2.me/submissions/2ddffbb2-d1c4-4be8-ba5d-7e9d4cfb8066

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_e4.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveIffGram
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_0e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixedStatement
import Definitions.hex_34.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineQuotientTensorDualStatement
import Definitions.hex_9a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitForOfTie
import Definitions.hex_ec.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumPart
import Definitions.hex_38.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitSumTensorDualOfCrys
import Theorems.hex_61.hex_50.Thm_GlobalTheory_WachTensor_unitSumTensorDual_of_crys
import Theorems.hex_23.hex_79.Thm_GlobalTheory_T_crystalline_quotient_tensor_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachTensor
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.UnitDualParts GlobalTheory.EtaleExact
open GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation (LocQuotCrys LocTensorCrys LocDualCrys)
set_option synthInstance.maxHeartbeats 400000
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.WachTensor
theorem _root_.solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P)
    (H : LocHW l P) (F : LocFon l P AI H) (hS : GlobalTheory.Per.IsStd P AI)
    (hU : GlobalTheory.IndefiniteRowSideFullHecke.GammaStableInverse.WachUnique l P H) (hF : GlobalTheory.IndefiniteRowSideFullHecke.WachLettersFreeness.WachLettersFree l P H) :
    UnitSumTensorDual l P AI H F := by
  obtain ⟨hq, ht, hd⟩ := GlobalTheory.T.crystalline_quotient_tensor_dual l P AI hS
  exact unitSumTensorDual_of_crys l P AI H F hq ht hd hU hF
end GlobalTheory.WachTensor
