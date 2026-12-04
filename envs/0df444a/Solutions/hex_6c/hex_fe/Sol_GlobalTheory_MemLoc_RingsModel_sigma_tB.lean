-- Prove2me | solution 1 for GlobalTheory.MemLoc.RingsModel.sigma_tB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:16:55.311233+00:00
-- url     : https://prove2.me/submissions/5b109803-31e7-45a2-ab5d-47c26c29c16b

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
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_MemLoc_InvDR_j_alg
import Theorems.hex_0f.hex_e6.Thm_GlobalTheory_MemLoc_TAct_t_act
import Theorems.hex_1e.hex_15.Thm_GlobalTheory_MemLoc_TFil_j_alg
import Theorems.hex_af.hex_86.Thm_GlobalTheory_MemLoc_ULaws_u_laws
import Theorems.hex_ae.hex_d9.Thm_GlobalTheory_MemLoc_plusToB_alg
import Theorems.hex_83.hex_35.Thm_GlobalTheory_MemLoc_plusToB_sig
import Theorems.hex_e8.hex_5a.Thm_GlobalTheory_MemLoc_sigP_alg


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
theorem _root_.solution (C : Core l) (g : GQ l) :
    Per.σB g C.tB = C.qB (((C.χ g : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) * C.tB := by
  have h1 : Per.σB g C.tB = algebraMap (Per.Acris l) (Per.Bcris l) (sigA g C.t) := by
    have := plusToB_sig g (algebraMap (Per.Acris l) (BcrisP l) C.t)
    rw [sigP_alg, plusToB_alg, plusToB_alg] at this
    exact this.symm
  rw [h1, TAct.t_act l C g, map_mul]
  congr 1
  apply (ULaws.u_laws l C).2.2.2.1
  rw [C.ι_j, InvDR.j_alg, ← C.o_sec.z]
  exact (C.ι_u (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) (((C.χ g : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]))).symm
end GlobalTheory.MemLoc.RingsModel
