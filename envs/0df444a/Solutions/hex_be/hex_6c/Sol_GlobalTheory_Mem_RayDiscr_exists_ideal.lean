-- Prove2me | solution 1 for GlobalTheory.Mem.RayDiscr.exists_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:20:34.813306+00:00
-- url     : https://prove2.me/submissions/0124928e-b73a-448b-81b5-c07cd61062b1

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_0e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldFinrankPowPrincipal
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_59.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemDifferentIdeal
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6d.hex_da.Thm_GlobalTheory_Mem_Fld_RayExp_heckeIdeal_pow
import Theorems.hex_8a.hex_45.Thm_GlobalTheory_NT_Model_heckeIdeal_mul
import Theorems.hex_fd.hex_8b.Thm_GlobalTheory_NT_Model_heckeIdeal_prime
import Theorems.hex_02.hex_ea.Thm_GlobalTheory_NT_heckeVal_of_unramIn
import Theorems.hex_fa.hex_9c.Thm_GlobalTheory_RayMaximal_isFrob_restrictNormal
import Theorems.hex_d6.hex_f9.Thm_GlobalTheory_RayMaximal_unramIn_of_tower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RayDiscr
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace GlobalTheory.Mem.RayDiscr
theorem _root_.solution {L' : Type} [Field L'] [NumberField L'] [Algebra K L'] [Algebra L' L] [IsScalarTower K L' L]
    [IsGalois K L'] {𝔪 : Ideal (𝓞 K)} (h : IsRayField K L 𝔪) (σ : L ≃ₐ[K] L) :
    ∃ I : Ideal (𝓞 K), I ≠ 0 ∧ IsCoprime I 𝔪 ∧ (∀ χ : (L ≃ₐ[K] L) →* ℂˣ, heckeIdeal L χ I = χ σ) ∧
      ∀ χ : (L' ≃ₐ[K] L') →* ℂˣ, heckeIdeal L' χ I = χ (AlgEquiv.restrictNormalHom L' σ) := by
  obtain ⟨hab, hun, hgen, -⟩ := h
  have hσ : σ ∈ Subgroup.closure _ := hgen ▸ Subgroup.mem_top σ
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨𝔭, hp, hx⟩ := hx
    refine ⟨𝔭.asIdeal, 𝔭.ne_bot, ?_, fun χ => ?_, fun χ => ?_⟩
    · rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      have := 𝔭.isMaximal.eq_of_le hne le_sup_left
      exact hp (Ideal.dvd_iff_le.2 (this ▸ le_sup_right))
    · rw [GlobalTheory.NT.Model.heckeIdeal_prime, heckeVal_of_unramIn L χ (hun 𝔭 hp) hx]
    · rw [GlobalTheory.NT.Model.heckeIdeal_prime, heckeVal_of_unramIn L' χ (GlobalTheory.RayMaximal.unramIn_of_tower (hun 𝔭 hp))
        (GlobalTheory.RayMaximal.isFrob_restrictNormal hx)]
      rfl
  | one =>
    exact ⟨1, one_ne_zero, isCoprime_one_left, fun χ => by rw [GlobalTheory.NT.Model.heckeIdeal_top, map_one, Units.val_one],
      fun χ => by rw [GlobalTheory.NT.Model.heckeIdeal_top, map_one, map_one, Units.val_one]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨I, hI, hc, h1, h2⟩ := hx
    obtain ⟨J, hJ, hc', h3, h4⟩ := hy
    refine ⟨I * J, mul_ne_zero hI hJ, hc.mul_left hc', fun χ => ?_, fun χ => ?_⟩
    · rw [GlobalTheory.NT.Model.heckeIdeal_mul L χ hI hJ, h1, h3, map_mul, Units.val_mul]
    · rw [GlobalTheory.NT.Model.heckeIdeal_mul L' χ hI hJ, h2, h4, map_mul, map_mul, Units.val_mul]
  | inv x _ hx =>
    obtain ⟨I, hI, hc, h1, h2⟩ := hx
    have e : x⁻¹ = x ^ (Nat.card (L ≃ₐ[K] L) - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel Nat.card_pos, pow_card_eq_one']
    refine ⟨I ^ (Nat.card (L ≃ₐ[K] L) - 1), pow_ne_zero _ hI, hc.pow_left, fun χ => ?_, fun χ => ?_⟩
    · rw [RayExp.heckeIdeal_pow L χ hI, h1, e, map_pow, Units.val_pow_eq_pow_val]
    · rw [RayExp.heckeIdeal_pow L' χ hI, h2, e, map_pow, map_pow, Units.val_pow_eq_pow_val]
end GlobalTheory.Mem.RayDiscr
