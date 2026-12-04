-- Prove2me | solution 1 for PositivityTheory.KCo.schr_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:33:42.806171+00:00
-- url     : https://prove2.me/submissions/946bdc0e-1a87-4b17-9c23-525304533a7f

import Definitions.hex_66.hex_42.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdMulRight
import Definitions.hex_db.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ExistsEqMulApplyZero
import Definitions.hex_0b.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdExistsInv
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_ef.hex_be.Thm_GlobalTheory_WeilM_isLocallyConstant_addChar
import Theorems.hex_64.hex_8c.Thm_GlobalTheory_WeilM_nonarch_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {k : Type} [Field k] {α β : Type} [Fintype α] [Fintype β]
variable [TopologicalSpace k] [ValuativeRel k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.KCo
theorem _root_.solution [Invertible (2 : k)] {ψ : AddChar k ℂ} (hψ : Continuous ψ) {κ : Type} [Fintype κ] (w : (κ → k) × (κ → k))
    {φ : (κ → k) → ℂ} (h : φ ∈ SB (κ → k)) : schr ψ w φ ∈ SB (κ → k) := by
  haveI := nonarch_field k
  have hl := GlobalTheory.WeilM.isLocallyConstant_addChar ψ hψ
  refine ⟨(hl.comp_continuous (by fun_prop)).mul (h.1.comp_continuous (by fun_prop)), ?_⟩
  exact (h.2.comp_homeomorph (Homeomorph.addRight w.1)).mul_left
end PositivityTheory.KCo
