-- Prove2me | solution 1 for GlobalTheory.SkewSelfDualInert.skew_isSelfDualAt_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:16:36.751495+00:00
-- url     : https://prove2.me/submissions/95b7281a-944a-49db-bf05-abf5a5ba58f4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_24.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerAddConjEqOneUnramifiedCm
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Definitions.hex_0f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewScalarSelfDualAtPlace
import Theorems.hex_5c.hex_39.Thm_GlobalTheory_SkewSelfDualInert_latLoc_le_of_smul
import Theorems.hex_c2.hex_47.Thm_GlobalTheory_SkewSelfDualInert_exists_delta_inert
import Theorems.hex_62.hex_78.Thm_GlobalTheory_SkewSelfDualInert_hE_smul_transpose
import Theorems.hex_88.hex_34.Thm_GlobalTheory_SkewSelfDualInert_form_smul_left
import Theorems.hex_b0.hex_e5.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_left
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_f3.hex_8c.Thm_GlobalTheory_AdelicU_SelfDual_latLoc_dualGlob
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_88.hex_cb.Thm_GlobalTheory_HermSelfDualLoc_isIntegral_iff_mem_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_7d.hex_64.Thm_GlobalTheory_SgSpan_form_smul_left
import Theorems.hex_1f.hex_ad.Thm_GlobalTheory_SkewDet_det_ne_zero_of_isSkew
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SkewSelfDualInert
open Formalism.UG
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.SkewSelfDualInert
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (d r s : ℕ) (W : Spc F E d), B.IsGood σ → W.IsSkew σ B r s → ∀ v : Pl F,
    IsEmpty (E →ₐ[F] Fv F v) → ∃ δ : E, δ ≠ 0 ∧ σ δ = -δ ∧ IsSelfDualAt σ (δ • W.Jᵀ) W.L v := by
  intro F E _ _ _ _ _ σ B d r s W hB hW v hv
  obtain ⟨δ, hδ0, hσδ, m, hm, ha, hb⟩ := exists_delta_inert F E σ B hB v hv
  refine ⟨δ, hδ0, hσδ, ?_⟩
  have hJ : (δ • W.Jᵀ).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_transpose]
    exact mul_ne_zero (pow_ne_zero _ hδ0) (GlobalTheory.SkewDet.det_ne_zero_of_isSkew F E σ B d r s W hW)
  set M : 𝓞 E := algebraMap (𝓞 F) (𝓞 E) m
  have hM : ∀ y : Fin d → E, M • y = (M : E) • y := fun y => rfl
  have h1 : ∀ y ∈ W.L, M • y ∈ GlobalTheory.AdelicU.SelfDual.dualGlob σ (δ • W.Jᵀ) W.L := by
    intro y hy x hx
    rw [hE_smul_transpose, hM, form_smul_left, ← GlobalTheory.HermSelfDualLoc.isIntegral_iff_mem_range]
    have := ha _ ((hW.dual y).1 hy x hx)
    convert this using 1; ring
  have h2 : ∀ y ∈ GlobalTheory.AdelicU.SelfDual.dualGlob σ (δ • W.Jᵀ) W.L, M • y ∈ W.L := by
    intro y hy
    refine (hW.dual _).2 fun x hx o => ?_
    obtain ⟨e, he⟩ := hy x hx
    rw [hE_smul_transpose] at he
    rw [hM, form_smul_left]
    have key : (o : E) * ((M : E) * form σ W.J y x) = ((o * e : 𝓞 E) : E) * ((M : E) / δ) := by
      have he' : ((o * e : 𝓞 E) : E) = (o : E) * (δ * form σ W.J y x) := by rw [← he]; rfl
      rw [he']; field_simp
    rw [key]; exact hb _
  unfold IsSelfDualAt
  rw [← GlobalTheory.AdelicU.SelfDual.latLoc_dualGlob hJ hW.lat]
  exact le_antisymm (latLoc_le_of_smul F E d v m hm _ _ h1) (latLoc_le_of_smul F E d v m hm _ _ h2)
end GlobalTheory.SkewSelfDualInert
