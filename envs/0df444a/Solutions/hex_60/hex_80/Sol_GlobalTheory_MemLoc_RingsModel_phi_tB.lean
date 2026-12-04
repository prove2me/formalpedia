-- Prove2me | solution 1 for GlobalTheory.MemLoc.RingsModel.phi_tB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:17:51.742554+00:00
-- url     : https://prove2.me/submissions/1c788b85-e127-40d4-ac80-af5cc837ecb7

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
import Theorems.hex_77.hex_50.Thm_GlobalTheory_MemLoc_TPhi_t_phi
import Theorems.hex_cf.hex_cc.Thm_GlobalTheory_MemLoc_phiP_alg
import Theorems.hex_ae.hex_d9.Thm_GlobalTheory_MemLoc_plusToB_alg
import Theorems.hex_37.hex_c9.Thm_GlobalTheory_MemLoc_plusToB_phi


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
theorem _root_.solution (C : Core l) : Per.φB l C.tB = ((l : ℕ) : Per.Bcris l) * C.tB := by
  have := plusToB_phi (algebraMap (Per.Acris l) (BcrisP l) C.t)
  rw [phiP_alg, plusToB_alg, plusToB_alg, TPhi.t_phi l C, map_mul, map_natCast] at this
  exact this.symm
end GlobalTheory.MemLoc.RingsModel
