-- Prove2me | solution 1 for GlobalTheory.TameSurj.exists_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:14:25.570158+00:00
-- url     : https://prove2.me/submissions/86862df5-eae3-4868-b1d3-f2002dcdb103

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_80.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootEqOfClose
import Definitions.hex_85.hex_75.Def_ReciprocityTheory_ClassFieldTheory_GlobalClassField_IsFrobAtMulOfMemInertiaGroup
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
import Definitions.hex_a8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemOfInteger
import Definitions.hex_45.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaActsOnTameRoot
import Theorems.hex_e0.hex_5a.Thm_GlobalTheory_TameSurj_ram_le
import Theorems.hex_89.hex_88.Thm_GlobalTheory_TameSurj_inert_fix_root
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7b.hex_91.Thm_ReciprocityTheory_DiscreteGroups_GlobalClassField_card_inertiaGroup
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2
open GlobalTheory GlobalTheory.TameSurj
variable {Ω : Type} [Field Ω]
open ReciprocityTheory.DiscreteGroups.GlobalClassField
namespace GlobalTheory.TameSurj
theorem _root_.solution {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsGalois E L]
    [Algebra L Ω] (A : ValuationSubring Ω) (P : HeightOneSpectrum (𝓞 E))
    [(primeOf (L := L) A).LiesOver P.asIdeal]
    (m : ℕ) (hm : ¬ A.valuation (m : Ω) < 1) (ϖ : 𝓞 E) (hϖ2 : ϖ ∉ P.asIdeal ^ 2) (π : L)
    (hπ : π ^ m = algebraMap E L ϖ) (hπ0 : π ≠ 0) (hπv : A.valuation (algebraMap L Ω π) < 1)
    (hgen : ∀ τ : L ≃ₐ[E] L, τ π = π → (∀ η : L, η ^ m = 1 → τ η = η) → τ = 1)
    (ζ : L) (hζ : ζ ^ m = 1) :
    ∃ τ ∈ inertiaGroup E L (primeOf (L := L) A), τ π = ζ * π := by
  classical
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (by simp)
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hπint : IsIntegral ℤ π := IsIntegral.of_pow hmpos (by
    rw [hπ]; exact ϖ.isIntegral_coe.map (algebraMap E L).toIntAlgHom)
  let πO : 𝓞 L := ⟨π, hπint⟩
  have hπQ : πO ∈ primeOf (L := L) A := hπv
  have hπm : πO ^ m = algebraMap (𝓞 E) (𝓞 L) ϖ := by
    apply RingOfIntegers.ext
    show π ^ m = algebraMap (𝓞 L) L (algebraMap (𝓞 E) (𝓞 L) ϖ)
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 E) E L, hπ]
  have hcard : m ≤ Nat.card (inertiaGroup E L (primeOf (L := L) A)) := by
    rw [card_inertiaGroup P (primeOf (L := L) A)]
    exact ram_le P (primeOf (L := L) A) m ϖ hϖ2 πO hπQ hπm
  let S : Finset L := Polynomial.nthRootsFinset m (1 : L)
  have hS : ∀ η : L, η ∈ S ↔ η ^ m = 1 := fun η => Polynomial.mem_nthRootsFinset hmpos 1
  have hScard : Nat.card S ≤ m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots m (1 : L))
  have hquot : ∀ τ : L ≃ₐ[E] L, (τ π / π) ^ m = 1 := fun τ => by
    rw [div_pow, ← map_pow, hπ, AlgEquiv.commutes, div_self]
    rw [← hπ]; exact pow_ne_zero _ hπ0
  let φ : inertiaGroup E L (primeOf (L := L) A) → S := fun τ => ⟨(τ : L ≃ₐ[E] L) π / π, (hS _).2 (hquot τ)⟩
  have hinj : Function.Injective φ := by
    intro τ₁ τ₂ h
    have h1 : (τ₁ : L ≃ₐ[E] L) π = (τ₂ : L ≃ₐ[E] L) π := by
      have := congrArg Subtype.val h
      simp only [φ] at this
      exact (div_left_inj' hπ0).mp this
    have key := hgen ((τ₂ : L ≃ₐ[E] L)⁻¹ * τ₁) (by
        rw [AlgEquiv.mul_apply, h1]
        exact (τ₂ : L ≃ₐ[E] L).symm_apply_apply π) (fun η hη => by
        rw [AlgEquiv.mul_apply, inert_fix_root τ₁.2 m hm hη]
        exact inert_fix_root (inv_mem τ₂.2) m hm hη)
    apply Subtype.ext
    rw [inv_mul_eq_one] at key
    exact key.symm
  have hbij := hinj.bijective_of_nat_card_le (hScard.trans hcard)
  obtain ⟨τ, hτ⟩ := hbij.2 ⟨ζ, (hS ζ).2 hζ⟩
  refine ⟨τ, τ.2, ?_⟩
  have := congrArg Subtype.val hτ
  simp only [φ] at this
  rw [← this, div_mul_cancel₀ _ hπ0]
end GlobalTheory.TameSurj
