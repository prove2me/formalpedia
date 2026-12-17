-- Prove2me | solution 1 for GlobalTheory.RSnm.mem_goodFns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:08:06.192806+00:00
-- url     : https://prove2.me/submissions/46f038e9-8193-432d-9a86-a040e9bf31c6

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_19.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeAdelicMatrixIntegralTranslate
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_d2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableOnMinAbsDetInvFundamentalDomainStatement
import Definitions.hex_c2.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinTypeIntegralEntireOfRapidDecayStatement
import Definitions.hex_2d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchwartzBruhatIntegrableMomentsStatement
import Definitions.hex_6f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsIntegralEntireTheta
import Theorems.hex_57.hex_7c.Thm_GlobalTheory_RSnm_bounded_of_decays
import Theorems.hex_97.hex_8d.Thm_GlobalTheory_RSnm_decays_smoothInf_invT
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_CuspQuot_continuous_smoothing
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_CuspRep_ContAut_continuous_of_isOpen_stab
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_fe.hex_e9.Thm_GlobalTheory_ShortVecDecay_Decays_smoothInf
import Theorems.hex_04.hex_16.Thm_GlobalTheory_ShortVecDecay_decays_of_mem
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_5e.hex_07.Thm_GlobalTheory_UAut_IsConstTermOn_continuous
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.ShortVecDecay
open GlobalTheory GlobalTheory.RSnm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.RSnm
theorem _root_.solution (ha : 0 < a) {π : CuspSub E a} (hπ : π.IsUnitary) {F : GA E a → ℂ}
    (hF : F ∈ π.V.map (Sm E a).subtype ⊔ GlobalTheory.JSW.smoothSpan π) : F ∈ goodFns a := by
  have hV : ∀ φ ∈ π.V, φ.1 ∈ goodFns (E := E) a := fun φ hφ =>
    ⟨ContAut.continuous_of_isOpen_stab E a φ (π.cusp φ hφ).1.level, decays_of_mem hπ hφ,
      decays_of_mem hπ.contra (show UpperTheory.V.TC.dualFn E a φ ∈ π.contra.V from ⟨φ, hφ, rfl⟩)⟩
  refine (sup_le ?_ (Submodule.span_le.2 ?_) : _ ≤ goodFns a) hF
  · rintro _ ⟨φ, hφ, rfl⟩
    exact hV φ hφ
  · rintro _ ⟨f, φ, hf, hφ, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hV φ hφ
    obtain ⟨C, hC⟩ := bounded_of_decays ha h2
    exact ⟨(GlobalTheory.CuspQuot.continuous_smoothing (volume : Measure (Lie E a)) ⟨hf.1, hf.2⟩ h1 hC :),
      h2.smoothInf hf.1.continuous hf.2.1 hf.2.2, decays_smoothInf_invT h3 hf.1.continuous hf.2.1 hf.2.2⟩
end GlobalTheory.RSnm
