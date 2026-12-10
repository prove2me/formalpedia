-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StableMod.isCuspForm_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T10:18:41.91519+00:00
-- url     : https://prove2.me/submissions/385d0d85-565c-4056-b1e1-7b75b9adfc85

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_b0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportSum
import Definitions.hex_d2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormLinearCombination
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_b8.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieDerivativeConvolutionKernelStatement
import Definitions.hex_35.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModerateGrowthConvolutionIntegralStatement
import Definitions.hex_ab.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L2ConvolutionLocallyCompactMemStatement
import Definitions.hex_58.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalSmoothModule
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_ea.hex_9c.Thm_GlobalTheory_AutGrowth_SmoothFinite_fin_cpt_comm
import Theorems.hex_03.hex_10.Thm_GlobalTheory_CuspStab_fin_cpt_comm
import Theorems.hex_81.hex_07.Thm_GlobalTheory_CuspStab_growth_mul
import Theorems.hex_be.hex_64.Thm_GlobalTheory_CuspStab_level_of_le
import Theorems.hex_82.hex_56.Thm_GlobalTheory_CuspStab_zfin_of_comm
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_ee.hex_d2.Thm_GlobalTheory_T_mem_zalg_commute_compactRep
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StableMod
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.StableMod
theorem _root_.solution (c : Kinf E a) {φ : Sm E a} (h : IsCuspForm φ) : IsCuspForm (cptRep E a c φ) := by
  open GlobalTheory.CuspStab in
  obtain ⟨hA, hC⟩ := h
  refine ⟨⟨fun γ g => ?_, ?_, ?_, ?_, fun g => ?_⟩, ?_⟩
  · change φ.1 (ratGL E a γ * g * infGL E a (Unitary.toUnits c)) = φ.1 (g * infGL E a (Unitary.toUnits c))
    rw [mul_assoc, hA.left]
  · exact level_of_le hA.level fun k hk => by
      change finRep E a k (cptRep E a c φ) = cptRep E a c φ
      rw [← Module.End.mul_apply, fin_cpt_comm, Module.End.mul_apply, hk]
  · have := hA.kfin
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun c => cptRep E a c φ))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨c', rfl⟩
    refine Submodule.subset_span ⟨c' * c, ?_⟩
    change _ = (cptRep E a c' * cptRep E a c) φ
    rw [← map_mul]
  · exact zfin_of_comm _ (fun z hz => GlobalTheory.T.mem_zalg_commute_compactRep E a c z hz) hA.zfin
  · obtain ⟨C, N, h1⟩ := growth_mul (Unitary.toUnits c) (hA.growth g)
    refine ⟨C, N, fun y => ?_⟩
    change ‖φ.1 (g * infGL E a y * infGL E a (Unitary.toUnits c))‖ ≤ _
    rw [mul_assoc, ← map_mul]
    exact h1 y
  · intro r h0 h1 _ _ μ 𝓕 hμ hF g
    change ∫ x in 𝓕, φ.1 (unip x * g * infGL E a (Unitary.toUnits c)) ∂μ = 0
    simp_rw [mul_assoc]
    exact hC r h0 h1 μ 𝓕 hμ hF (g * infGL E a (Unitary.toUnits c))
end GlobalTheory.CompanionTheory.StableMod
