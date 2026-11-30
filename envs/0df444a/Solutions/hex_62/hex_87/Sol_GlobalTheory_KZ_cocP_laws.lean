-- Prove2me | solution 1 for GlobalTheory.KZ.cocP_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:53:05.973866+00:00
-- url     : https://prove2.me/submissions/2895dc80-c465-4308-9d71-ad49486d4d68

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DehomogeniseBinaryPolyHomogeneousEquivSlashStatement
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusBasicLaws
import Definitions.hex_ba.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PotentialCocycleDehomogenisedLaws
import Theorems.hex_b7.hex_6c.Thm_GlobalTheory_KZ_CocPot_hom_inc
import Theorems.hex_cb.hex_6d.Thm_GlobalTheory_KZ_CocPot_inc_eq
import Theorems.hex_5d.hex_fd.Thm_GlobalTheory_KZ_CocPot_inc_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_cd.hex_d5.Thm_GlobalTheory_KZ_Betti_polySlash_isHomogeneous
import Theorems.hex_1f.hex_1f.Thm_GlobalTheory_T_dehomogeniseBinaryPoly_homogeneous_equiv_slash
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ
open CocPot
namespace GlobalTheory.KZ
theorem _root_.solution : ∀ (w N l : ℕ), 0 < N → 0 < l → (∀ F ∈ Pot ℂ w (Gam N l), cocP (GlobalTheory.HeckeFamilyMatrices.Lev N l) F ∈ GlobalTheory.HeckeFamilyMatrices.Z1 (GlobalTheory.HeckeFamilyMatrices.Lev N l) w ∧ (∀ γ : GlobalTheory.HeckeFamilyMatrices.Lev N l, ∀ τ ∈ Hs, deh (slP ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) (F (mob (ofSL γ) τ)) - F τ) = cocP (GlobalTheory.HeckeFamilyMatrices.Lev N l) F γ) ∧ (cocP (GlobalTheory.HeckeFamilyMatrices.Lev N l) F ∈ GlobalTheory.HeckeFamilyMatrices.B1 (GlobalTheory.HeckeFamilyMatrices.Lev N l) w → F ∈ Triv ℂ w (Gam N l))) ∧ (∀ F G, cocP (GlobalTheory.HeckeFamilyMatrices.Lev N l) (F + G) = cocP (GlobalTheory.HeckeFamilyMatrices.Lev N l) F + cocP (GlobalTheory.HeckeFamilyMatrices.Lev N l) G) ∧ (∀ (c : ℂ) F, cocP (GlobalTheory.HeckeFamilyMatrices.Lev N l) (c • F) = c • cocP (GlobalTheory.HeckeFamilyMatrices.Lev N l) F) := by
  intro w N l _ _
  obtain ⟨d1, d2, d3, d4⟩ := GlobalTheory.T.dehomogeniseBinaryPoly_homogeneous_equiv_slash w
  refine ⟨fun F hF => ⟨⟨fun γ => ?_, fun γ δ => ?_⟩, fun γ τ hτ => ?_, fun hB => ?_⟩, fun F G => ?_, fun c F => ?_⟩
  · exact d2 _ (hom_inc hF _ _)
  · have hγ : (γ : SL(2, ℤ)) ∈ Gam N l := γ.2
    have key := inc_mul hF hγ (δ : SL(2, ℤ))
    have e1 := d1 ((δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) _ (hom_inc hF (γ : SL(2, ℤ)) Complex.I)
    show deh (slP (((γ * δ : GlobalTheory.HeckeFamilyMatrices.Lev N l) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
        (F (mob (ofSL ((γ * δ : GlobalTheory.HeckeFamilyMatrices.Lev N l) : SL(2, ℤ))) Complex.I)) - F Complex.I) = _
    rw [Subgroup.coe_mul, key, map_add, e1]
    rfl
  · show _ = deh _
    rw [inc_eq hF (show (γ : SL(2, ℤ)) ∈ Gam N l from γ.2) hτ]
  · obtain ⟨⟨q, hq⟩, hqe⟩ := hB
    obtain ⟨p, hp, rfl⟩ := d3 q hq
    refine ⟨fun z => F z - p, p, fun γ hγ z hz => ?_, fun z _ => by ring⟩
    have e := congrFun hqe ⟨γ, hγ⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.pi_apply, LinearMap.sub_apply,
      LinearMap.id_apply] at e
    change _ = deh _ at e
    rw [← d1 _ _ hp, ← map_sub] at e
    have e2 := d4 _ _ ((Betti.polySlash_isHomogeneous _ hp).sub hp) (hom_inc hF _ _) e
    have e3 := inc_eq hF hγ hz
    simp only [map_sub]
    linear_combination e3 - e2
  · funext γ
    simp only [cocP, Pi.add_apply, map_add, map_sub]
    abel
  · funext γ
    simp only [cocP, Pi.smul_apply, map_smul, map_sub, smul_sub]
end GlobalTheory.KZ
