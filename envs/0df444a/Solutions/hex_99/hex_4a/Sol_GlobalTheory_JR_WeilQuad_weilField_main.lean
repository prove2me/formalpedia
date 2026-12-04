-- Prove2me | solution 1 for GlobalTheory.JR.WeilQuad.weilField_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:17:11.560533+00:00
-- url     : https://prove2.me/submissions/d2acfffd-2bbd-48ac-a55c-ce4ccd7bd17f

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_6c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStableGauss
import Definitions.hex_96.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Sl2PresentationRelationsStatement
import Definitions.hex_b8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuadraticWeilUnipotentTorusPreserveTestStatement
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuadraticWeilFourierPreservesTestAdditiveStatement
import Definitions.hex_7c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormGroupSignMulAndNegOneStatement
import Definitions.hex_2a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuadraticWeilTorusMulUnipotentCommuteStatement
import Definitions.hex_44.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuadraticWeilFourierCompSmulStatement
import Definitions.hex_e5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStableQuadraticGaussIntegralStatement
import Definitions.hex_52.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuadraticWeilFOpNOpFOpGaussStatement
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableQuadraticGaussIntegralSqEqOneStatement
import Definitions.hex_9b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableQuadraticGaussIntegralTransformWeilStatement
import Definitions.hex_32.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilRepresentationQuadraticFieldExists
import Theorems.hex_a5.hex_39.Thm_GlobalTheory_JR_WeilQuad_fOp_smul
import Theorems.hex_ad.hex_9c.Thm_GlobalTheory_JR_WeilQuad_nOp_smul
import Theorems.hex_60.hex_42.Thm_GlobalTheory_JR_WeilQuad_nOp_zero
import Theorems.hex_6a.hex_aa.Thm_GlobalTheory_JR_WeilQuad_nOp_add
import Theorems.hex_9f.hex_aa.Thm_GlobalTheory_JR_WeilQuad_mOp_one
import Theorems.hex_d6.hex_43.Thm_GlobalTheory_JR_WeilQuad_mOp_mul
import Theorems.hex_bc.hex_d6.Thm_GlobalTheory_JR_WeilQuad_rel_ww
import Theorems.hex_dd.hex_70.Thm_GlobalTheory_JR_WeilQuad_rel_wm
import Theorems.hex_7c.hex_1a.Thm_GlobalTheory_JR_WeilQuad_rel_wnw
import Theorems.hex_c6.hex_f8.Thm_GlobalTheory_T_exists_hom_specialLinearGroup_of_relations
import Theorems.hex_83.hex_46.Thm_GlobalTheory_T_exists_stable_quadraticGaussIntegral
import Theorems.hex_3a.hex_57.Thm_GlobalTheory_T_normGroupSign_mul_and_neg_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_T_quadraticWeilFourier_comp_smul
import Theorems.hex_ba.hex_95.Thm_GlobalTheory_T_quadraticWeilFourier_preserves_test_additive
import Theorems.hex_8e.hex_93.Thm_GlobalTheory_T_quadraticWeilTorus_mul_unipotent_commute
import Theorems.hex_7a.hex_ce.Thm_GlobalTheory_T_quadraticWeil_fOp_nOp_fOp_gauss
import Theorems.hex_3b.hex_6b.Thm_GlobalTheory_T_quadraticWeil_unipotent_torus_preserve_test
import Theorems.hex_ad.hex_a7.Thm_GlobalTheory_T_stableQuadraticGaussIntegral_sq_eq_one
import Theorems.hex_7a.hex_19.Thm_GlobalTheory_T_stableQuadraticGaussIntegral_transform_weil
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
open GlobalTheory.JR GlobalTheory.JR.WeilQuad Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.WeilQuad
open Classical
namespace GlobalTheory.JR.WeilQuad
theorem _root_.solution : WeilField := by
  intro F E _ _ _ _ _ A hK hL ψ hψ x μ hμ ω hω
  have H : Hyp A ψ x μ ω := ⟨hK, hL, hψ, hμ, hω⟩
  have h2a := GlobalTheory.T.quadraticWeil_unipotent_torus_preserve_test F E A ψ x μ ω H
  have h2b := GlobalTheory.T.quadraticWeilFourier_preserves_test_additive F E A ψ x μ ω H
  obtain ⟨hmul, hneg⟩ := GlobalTheory.T.normGroupSign_mul_and_neg_one F E A ψ x μ ω H
  obtain ⟨G₁, hG₁⟩ := GlobalTheory.T.exists_stable_quadraticGaussIntegral F E A ψ x μ ω H 1
  have hsq := GlobalTheory.T.stableQuadraticGaussIntegral_sq_eq_one F E A ψ x μ ω H G₁ hG₁
  have hG0 : G₁ ≠ 0 := by rintro rfl; norm_num at hsq
  let S := testSub A.L
  let Nz : A.K → Module.End ℂ S := fun z =>
    { toFun := fun f => ⟨nOp A ψ x z f, (h2a f f.2).1 z⟩
      map_add' := fun f g => Subtype.ext (funext fun y => by
        change nOp A ψ x z ((f : A.L → ℂ) + g) y = nOp A ψ x z f y + nOp A ψ x z g y
        simp [nOp, mul_add])
      map_smul' := fun c f => Subtype.ext (by
        change nOp A ψ x z (c • (f : A.L → ℂ)) = c • nOp A ψ x z f
        exact nOp_smul A ψ x z c f) }
  let Ms : A.Kˣ → Module.End ℂ S := fun s =>
    { toFun := fun f => ⟨mOp A ω s f, (h2a f f.2).2 s⟩
      map_add' := fun f g => Subtype.ext (funext fun y => by
        change mOp A ω s ((f : A.L → ℂ) + g) y = mOp A ω s f y + mOp A ω s g y
        simp [mOp, mul_add])
      map_smul' := fun c f => Subtype.ext (funext fun y => by
        change mOp A ω s (c • (f : A.L → ℂ)) y = c • mOp A ω s f y
        simp [mOp]; ring) }
  let Tw : Module.End ℂ S :=
    { toFun := fun f => ⟨G₁⁻¹ • fOp A ψ x μ f, S.smul_mem _ (h2b f f.2).1⟩
      map_add' := fun f g => Subtype.ext (by
        change G₁⁻¹ • fOp A ψ x μ ((f : A.L → ℂ) + g) = G₁⁻¹ • fOp A ψ x μ f + G₁⁻¹ • fOp A ψ x μ g
        rw [(h2b f f.2).2 g g.2, smul_add])
      map_smul' := fun c f => Subtype.ext (by
        change G₁⁻¹ • fOp A ψ x μ (c • (f : A.L → ℂ)) = c • (G₁⁻¹ • fOp A ψ x μ f)
        rw [fOp_smul, smul_smul, smul_smul, mul_comm]) }
  have e1 : Nz 0 = 1 := LinearMap.ext fun f => Subtype.ext (nOp_zero A ψ x f)
  have e2 : ∀ a b, Nz (a + b) = Nz a * Nz b := fun a b =>
    LinearMap.ext fun f => Subtype.ext (nOp_add A ψ x a b f)
  have e3 : Ms 1 = 1 := LinearMap.ext fun f => Subtype.ext (mOp_one A H f)
  have e4 : ∀ a b, Ms (a * b) = Ms a * Ms b := fun a b =>
    LinearMap.ext fun f => Subtype.ext (mOp_mul A hmul a b f)
  have e5 : ∀ s z, Ms s * Nz z = Nz ((s : A.K) ^ 2 * z) * Ms s := fun s z =>
    LinearMap.ext fun f => Subtype.ext (GlobalTheory.T.quadraticWeilTorus_mul_unipotent_commute F E A ψ x μ ω H s z f)
  have e6 : Tw * Tw = Ms (-1) := LinearMap.ext fun f => Subtype.ext (rel_ww A H hneg hsq f f.2)
  have e7 : ∀ s, Tw * Ms s = Ms s⁻¹ * Tw := fun s => LinearMap.ext fun f =>
    Subtype.ext (rel_wm A H hmul G₁ s f (GlobalTheory.T.quadraticWeilFourier_comp_smul F E A ψ x μ ω H s f f.2))
  have e8 : ∀ u : A.Kˣ, Tw * Nz u * Tw = Nz (-((u⁻¹ : A.Kˣ) : A.K)) * Ms (-u⁻¹) * Tw * Nz (-((u⁻¹ : A.Kˣ) : A.K)) :=
    fun u => LinearMap.ext fun f => Subtype.ext (by
      obtain ⟨G, hG⟩ := GlobalTheory.T.exists_stable_quadraticGaussIntegral F E A ψ x μ ω H u
      exact rel_wnw A H hmul hneg hG0 u G (GlobalTheory.T.stableQuadraticGaussIntegral_transform_weil F E A ψ x μ ω H u G G₁ hG hG₁) f
        (GlobalTheory.T.quadraticWeil_fOp_nOp_fOp_gauss F E A ψ x μ ω H u G hG f f.2))
  obtain ⟨ρ, hρn, hρm, hρw⟩ := GlobalTheory.T.exists_hom_specialLinearGroup_of_relations A.K hK (Module.End ℂ S) Nz Ms Tw e1 e2 e3 e4 e5 e6 e7 e8
  refine ⟨G₁⁻¹, fun g φ => if h : IsTest φ then ((ρ g ⟨φ, h⟩ : S) : A.L → ℂ) else 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g f hf
    simp only [dif_pos hf]
    exact (ρ g ⟨f, hf⟩).2
  · intro f hf
    simp [dif_pos hf]
  · intro g h f hf
    have hh : IsTest ((ρ h ⟨f, hf⟩ : S) : A.L → ℂ) := (ρ h ⟨f, hf⟩).2
    simp only [dif_pos hf, dif_pos hh, map_mul, Module.End.mul_apply]
  · intro g c f f' hf hf'
    have hc : IsTest (c • f + f') := S.add_mem (S.smul_mem c hf) hf'
    simp only [dif_pos hf, dif_pos hf', dif_pos hc]
    have : (⟨c • f + f', hc⟩ : S) = c • ⟨f, hf⟩ + ⟨f', hf'⟩ := rfl
    rw [this, map_add, map_smul]
    rfl
  · intro φ hφ
    refine ⟨fun z y => ?_, fun s y => ?_, fun y => ?_⟩
    · simp only [dif_pos hφ, hρn]; rfl
    · simp only [dif_pos hφ, hρm]; rfl
    · simp only [dif_pos hφ, hρw]; rfl
end GlobalTheory.JR.WeilQuad
