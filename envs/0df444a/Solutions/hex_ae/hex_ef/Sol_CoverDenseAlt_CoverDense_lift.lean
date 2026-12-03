-- Prove2me | solution 1 for CoverDenseAlt.CoverDense.lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T23:19:07.615179+00:00
-- url     : https://prove2.me/submissions/677b0783-a22f-4d97-8021-3069d6e622db

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Definitions.hex_ab.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointExtend
import Definitions.hex_ff.hex_e8.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsOverNumberFields
import Theorems.hex_6d.hex_bc.Thm_CoverDenseAlt_CoverDense_aeval_eq_zero_of_spec
import Theorems.hex_95.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_homog_coordProd
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_83.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_scale_ce8ed09d11e6
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open CoverDenseAlt CoverDenseAlt.CoverDense
open GlobalTheory.CompanionTheory.Ar.LocVal (homog_mul homog_coordProd aeval_scale)
open GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts
namespace CoverDenseAlt.CoverDense
theorem _root_.solution {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] {ι₁ : K₁ → Type} {ι₂ : K₂ → Type} [∀ k, Fintype (ι₁ k)]
    [∀ k, Fintype (ι₂ k)] {Ω L B : Type} [Field Ω] [Field L] [CommRing B] (j : B →+* Ω) (χ : B →+* L)
    (y : (Σ k, ι₁ k) → Ω) (c : ∀ k, ι₁ k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (b : (Σ k, ι₂ k) → Ω) (w : (Σ k, ι₂ k) → L)
    (U : (Σ k, ι₂ k) → B) (t : K₂ → Ω) (ht : ∀ k, t k ≠ 0) (s : K₂ → L) (hb : ∀ p, b p = t p.1 * j (U p))
    (hw : ∀ p, w p = s p.1 * χ (U p)) (hw0 : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) (f : MRing ι₁)
    (u : Option (Σ k, ι₁ k) → Ω) (hu : ∀ p, u (some p) = y p / y ⟨p.1, c p.1⟩)
    (hf : aeval (fun p => u (some p)) f * u none = 1) (v : Option (Σ k, ι₁ k) → L)
    (hv : ∀ g : MvPolynomial (Option (Σ k, ι₁ k)) B, eval₂Hom j u g = 0 → eval₂Hom χ v g = 0) :
    joinVec (fun p => v (some p)) w ∈ ptsOver L (mCoordIdeal (joinVec y b)) ∧
      aeval (fun p => v (some p)) f ≠ 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k
    cases k with
    | inl k =>
      refine ⟨c k, ?_⟩
      have h1 := hv (X (some ⟨k, c k⟩) - 1) (by
        rw [map_sub, map_one, eval₂Hom_X', hu]
        exact sub_eq_zero.mpr (div_self (hc k)))
      rw [map_sub, map_one, eval₂Hom_X', sub_eq_zero] at h1
      show v (some ⟨k, c k⟩) ≠ 0
      rw [h1]
      exact one_ne_zero
    | inr k => exact hw0 k
  · refine aeval_eq_zero_of_spec (eval₂Hom j u) (eval₂Hom χ v) hv
      (joinVec (fun p => X (some p)) (fun p => C (U p))) _ _
      (Sum.elim (fun k => y ⟨k, c k⟩) t) ?_ (Sum.elim (fun _ => 1) s) ?_ ?_
    · intro k
      cases k with
      | inl k => exact hc k
      | inr k => exact ht k
    · funext ⟨k, r⟩
      cases k with
      | inl k =>
        show y ⟨k, r⟩ = y ⟨k, c k⟩ * eval₂Hom j u (X (some ⟨k, r⟩))
        rw [eval₂Hom_X', hu]
        exact (mul_div_cancel₀ _ (hc k)).symm
      | inr k =>
        show b ⟨k, r⟩ = t k * eval₂Hom j u (C (U ⟨k, r⟩))
        rw [eval₂Hom_C]
        exact hb ⟨k, r⟩
    · funext ⟨k, r⟩
      cases k with
      | inl k =>
        show v (some ⟨k, r⟩) = 1 * eval₂Hom χ v (X (some ⟨k, r⟩))
        rw [eval₂Hom_X', one_mul]
      | inr k =>
        show w ⟨k, r⟩ = s k * eval₂Hom χ v (C (U ⟨k, r⟩))
        rw [eval₂Hom_C]
        exact hw ⟨k, r⟩
  · have key : ∀ {T : Type} [Field T] (τ : B →+* T) (x : Option (Σ k, ι₁ k) → T),
        eval₂Hom τ x (eval₂Hom (Int.castRingHom _) (fun p => X (some p)) f) = aeval (fun p => x (some p)) f := by
      intro T _ τ x
      have e : (eval₂Hom τ x).comp (eval₂Hom (Int.castRingHom _) (fun p : Σ k, ι₁ k => X (some p))) =
          (aeval (fun p => x (some p)) : MRing ι₁ →ₐ[ℤ] T).toRingHom :=
        MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun p => by simp
      exact DFunLike.congr_fun e f
    have h1 := hv (eval₂Hom (Int.castRingHom _) (fun p => X (some p)) f * X none - 1) (by
      rw [map_sub, map_one, map_mul, key, eval₂Hom_X']
      exact sub_eq_zero.mpr hf)
    rw [map_sub, map_one, map_mul, key, sub_eq_zero] at h1
    exact left_ne_zero_of_mul_eq_one h1
end CoverDenseAlt.CoverDense
