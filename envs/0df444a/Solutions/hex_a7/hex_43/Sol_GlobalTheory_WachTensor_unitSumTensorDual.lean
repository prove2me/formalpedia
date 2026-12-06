-- Prove2me | solution 1 for GlobalTheory.WachTensor.unitSumTensorDual
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:41:02.195941+00:00
-- url     : https://prove2.me/submissions/f2a12e72-bcf7-46c8-8397-7e7025438f16

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_e4.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveIffGram
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_0e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixedStatement
import Definitions.hex_34.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineQuotientTensorDualStatement
import Definitions.hex_9a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitForOfTie
import Definitions.hex_ec.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumPart
import Definitions.hex_38.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitSumTensorDualOfCrys
import Theorems.hex_23.hex_79.Thm_GlobalTheory_T_crystalline_quotient_tensor_dual
import Theorems.hex_aa.hex_89.Thm_GlobalTheory_WachSum_sumPart
import Theorems.hex_83.hex_6b.Thm_GlobalTheory_WachTensor_descends
import Theorems.hex_23.hex_ea.Thm_GlobalTheory_WachTensor_dualFor
import Theorems.hex_ba.hex_bf.Thm_GlobalTheory_WachTensor_isFractionRing_OL
import Theorems.hex_44.hex_de.Thm_GlobalTheory_WachTensor_map_ne_top
import Theorems.hex_88.hex_d8.Thm_GlobalTheory_WachTensor_tensorFor
import Theorems.hex_c4.hex_74.Thm_GlobalTheory_WachUnit_unitPart
import Theorems.hex_79.hex_4f.Thm_P2M_GlobalTheory_WachTensor__RW_surjective_18418cb560b9
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

section
noncomputable section
namespace GlobalTheory.WachTensor
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.UnitDualParts GlobalTheory.EtaleExact
open GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation (LocQuotCrys LocTensorCrys LocDualCrys)
set_option synthInstance.maxHeartbeats 400000
variable {l : ℕ} [Fact l.Prime]
theorem unitSumTensorDual_of_crys (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P)
    (H : LocHW l P) (F : LocFon l P AI H) (hq : LocQuotCrys l P) (ht : LocTensorCrys l P)
    (hd : LocDualCrys l P) (hU : GlobalTheory.IndefiniteRowSideFullHecke.GammaStableInverse.WachUnique l P H)
    (hF : GlobalTheory.IndefiniteRowSideFullHecke.WachLettersFreeness.WachLettersFree l P H) : UnitSumTensorDual l P AI H F := by
  unfold GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation.LocQuotCrys GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation.LocTensorCrys GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation.LocDualCrys
    GlobalTheory.IndefiniteRowSideFullHecke.GammaStableInverse.WachUnique at *
  have : ∀ LL : FinExt l, IsFractionRing ↥(OL LL) ↥LL.1 := isFractionRing_OL
  refine ⟨GlobalTheory.WachUnit.unitPart l P AI H F, GlobalTheory.WachSum.sumPart l P H, fun K s LL h => ?_,
    fun K s LL h => ?_⟩
  · have := this LL
    exact tensorFor (F.E K s LL h).tie (fun m hm => map_ne_top (F.E K s LL h) m hm)
      (φRW_surjective LL) (descends (F.E K s LL h)) (hq K LL) (ht K LL) (hU K s LL h) (hF K s LL h)
  · have := this LL
    exact dualFor (F.E K s LL h).tie (fun m hm => map_ne_top (F.E K s LL h) m hm) (φRW_surjective LL)
      (descends (F.E K s LL h)) (hq K LL) (hd K LL) (hU K s LL h) (hF K s LL h)
end GlobalTheory.WachTensor
end
end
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
theorem solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P)
    (H : LocHW l P) (F : LocFon l P AI H) (hS : GlobalTheory.Per.IsStd P AI)
    (hU : GlobalTheory.IndefiniteRowSideFullHecke.GammaStableInverse.WachUnique l P H) (hF : GlobalTheory.IndefiniteRowSideFullHecke.WachLettersFreeness.WachLettersFree l P H) :
    UnitSumTensorDual l P AI H F := by
  obtain ⟨hq, ht, hd⟩ := GlobalTheory.T.crystalline_quotient_tensor_dual l P AI hS
  exact unitSumTensorDual_of_crys l P AI H F hq ht hd hU hF
