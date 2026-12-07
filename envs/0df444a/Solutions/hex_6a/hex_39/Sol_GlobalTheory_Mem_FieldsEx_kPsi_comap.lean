-- Prove2me | solution 1 for GlobalTheory.Mem.FieldsEx.kPsi_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:31.632637+00:00
-- url     : https://prove2.me/submissions/1682a60e-b837-4561-8961-80def45d55e0

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_62.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKummerFieldOfPowerIdealRootsStatement
import Definitions.hex_47.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllipticTorsionPointCoordinatesFiniteStatement
import Definitions.hex_13.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgebraicOfEllipticTorsionCoordinatesFiniteStatement
import Definitions.hex_8e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldFinrankPowPrincipalStatement
import Definitions.hex_f0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdFinrankStatement
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotInjectiveTwoPrimesEqualNormCofiniteStatement
import Definitions.hex_f5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwoPrimesSameNormOfTrivialFrobeniusStatement
import Definitions.hex_40.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureFrobeniusElementsEqTopStatement
import Definitions.hex_a4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormModEqOneOfPrincipalRayClassStatement
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityMemRayClassFieldOfMultipleStatement
import Definitions.hex_a1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorPowPrimeOneModModulusStatement
import Definitions.hex_29.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterValueViaPowerGeneratorStatement
import Definitions.hex_87.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharacterValueMemKummerFieldStatement
import Definitions.hex_0c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdHstar
import Theorems.hex_73.hex_19.Thm_GlobalTheory_Mem_FieldsEx_image_comap
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_2a.hex_4d.Thm_GlobalTheory_Mem_BaseExt_conjugate_emb_apply
import Theorems.hex_71.hex_b9.Thm_GlobalTheory_Mem_BaseExt_extend_span
import Theorems.hex_78.hex_57.Thm_GlobalTheory_Mem_BaseExt_prod_typeExp
import Theorems.hex_2f.hex_20.Thm_GlobalTheory_Mem_BaseExt_typeExp_add
import Theorems.hex_7c.hex_ac.Thm_GlobalTheory_Mem_FieldsEx_typeNorm_of_kummer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.BaseExt
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.FieldsEx
namespace GlobalTheory.Mem.FieldsEx
theorem _root_.solution {R : Ranks} (H : Host R) {F K : IntermediateField ℚ ℂ} (hFK : F ≤ K) [FiniteDimensional ℚ F]
    (hV : kummerField H.φ₀ (classNumber H.E) ≤ F) (e : H.E →+* K) (he : ∀ a, (e a : ℂ) = H.φ₀ a) (p q : ℕ)
    (𝔞 : Ideal (𝓞 H.E)) (h𝔞 : 𝔞 ≠ ⊥) : ∃ β : F.comap K.val, β ≠ 0 ∧
    Submodule.span (𝓞 (F.comap K.val)) {β} =
      ∏ g : Tau R,
        (Submodule.span (𝓞 (F.comap K.val)) {x : F.comap K.val | ∃ a ∈ 𝔞, (x : K) = e (H.sigmaOf g (a : H.E))} ^ p *
          Submodule.span (𝓞 (F.comap K.val))
            {x : F.comap K.val | ∃ a ∈ 𝔞, (x : K) = e (H.sigmaOf g (H.conj (a : H.E)))} ^ q) ∧
    ∀ σ : F.comap K.val →+* ℂ, ‖σ β‖ ^ 2 = (Ideal.absNorm 𝔞 : ℝ) ^ (p + q) := by
  have hcm : IsCMField H.E := H.isCMField_hostE
  have hgal : IsGalois ℚ H.E := H.hostE_isGalois
  let f := toComap hFK
  obtain ⟨β, hβ, hsp, hn⟩ := typeNorm_of_kummer _ (typeExp H p q) _ (typeExp_add H _ _) F hV 𝔞 h𝔞
  refine ⟨f β, (map_ne_zero f).2 hβ, ?_, fun σ => hn (σ.comp f)⟩
  have h := congrArg (extend f) hsp
  rw [prod_typeExp, extend_span, Set.image_singleton, map_prod] at h
  refine h.trans (Finset.prod_congr rfl fun g _ => ?_)
  have e1 := image_comap hFK 𝔞 (H.emb g) (fun a => e (H.sigmaOf g a)) fun _ => he _
  have e2 := image_comap hFK 𝔞 (ComplexEmbedding.conjugate (H.emb g)) (fun a => e (H.sigmaOf g (H.conj a)))
    fun a => (he _).trans (conjugate_emb_apply H g a).symm
  rw [map_mul, map_pow, map_pow]
  exact congrArg₂ (· * ·) (congrArg (· ^ p) e1) (congrArg (· ^ q) e2)
end GlobalTheory.Mem.FieldsEx
