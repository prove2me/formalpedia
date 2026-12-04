-- Prove2me | solution 1 for GlobalTheory.MemLoc.RingsModel.inv_t_not_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:20.47834+00:00
-- url     : https://prove2.me/submissions/ef417961-a4c3-49f6-8652-be3b266c4e95

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_ac.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRGaloisInvariantsEqFinExt
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_ec.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisGaloisActionFontaineTEqCyclotomic
import Definitions.hex_5f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFontaineTEqMul
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLaws
import Definitions.hex_d2.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IotaInjOfTensorInj
import Theorems.hex_50.hex_cc.Thm_GlobalTheory_MemLoc_BdRField_bdR_isField
import Theorems.hex_c3.hex_e9.Thm_GlobalTheory_MemLoc_core_t_unit_fil
import Theorems.hex_f1.hex_7a.Thm_GlobalTheory_MemLoc_thetaD_onto_ker
import Theorems.hex_ad.hex_26.Thm_P2M_GlobalTheory_MemLoc_Core___plusToB_de504e1725db


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.RingsModel
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.RingsModel
theorem _root_.solution (C : Core l) (x : BcrisP l) : plusToB l x * C.tB ≠ 1 := by
  intro h
  have h2 := congrArg C.ι h
  rw [map_mul, map_one, C.ι_plusToB, Core.tB, C.ι_j, ← map_mul,
    ← map_one (algebraMap (Per.BdRp l) (Per.BdR l))] at h2
  have h3 := congrArg (Per.θD l) ((BdRField.bdR_isField l).2.1 h2)
  have h4 : Per.θD l (C.j C.t) = 0 := by
    have := (core_t_unit_fil l C).2.1
    rw [← (thetaD_onto_ker l).2] at this
    exact this
  rw [map_mul, h4, mul_zero, map_one] at h3
  exact zero_ne_one h3
end GlobalTheory.MemLoc.RingsModel
