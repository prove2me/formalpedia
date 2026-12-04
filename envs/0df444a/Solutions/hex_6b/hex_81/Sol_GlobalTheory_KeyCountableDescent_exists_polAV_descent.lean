-- Prove2me | solution 1 for GlobalTheory.KeyCountableDescent.exists_polAV_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:02:04.864491+00:00
-- url     : https://prove2.me/submissions/da24ba03-b742-4794-a9e8-938626eb2e7d

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProjByBaseChange
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_4f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MorphismDescendsToSubring
import Definitions.hex_b6.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsCountableLocalPidSubring
import Definitions.hex_72.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_VeryAmpleByDescendsCountableSubringStatement
import Definitions.hex_c6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRefinementOfIsLimit
import Definitions.hex_c5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GrpObjDescendsFaithfullyFlat
import Definitions.hex_a3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PolarisationOfFaithfullyFlat
import Definitions.hex_a5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfUnit
import Definitions.hex_9c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyDataDescendCountableSubrings
import Theorems.hex_08.hex_66.Thm_GlobalTheory_KeyCountableDescent_exists_isPullback_prod
import Theorems.hex_8e.hex_a3.Thm_GlobalTheory_AbLaw_Segre_isProjBy_of_isPullback
import Theorems.hex_6c.hex_f7.Thm_GlobalTheory_AbLaw_isProjBy_baseChange
import Theorems.hex_8f.hex_78.Thm_GlobalTheory_AbLaw_isProper_of_isProjBy
import Theorems.hex_4d.hex_6f.Thm_GlobalTheory_AbProj_isProjBy_of_isPullback
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_89.hex_11.Thm_GlobalTheory_GaloisDescent_contract_smul
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_GaloisDescent_mem_rationalPart
import Theorems.hex_55.hex_0e.Thm_GlobalTheory_GaloisDescent_quotientEquivOfMapEq_tmul
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_GaloisDescent_rationalPart_baseChange
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_GaloisDescent_twist_id
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_d3.hex_e7.Thm_GlobalTheory_GrpDescent_grpObj_descends_faithfullyFlat
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9d.hex_04.Thm_GlobalTheory_LBLimit_lb_descends_to_fg_subring
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_2d.hex_9b.Thm_GlobalTheory_PolFlatDescent_polarisation_of_faithfullyFlat
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_7d.hex_b5.Thm_GlobalTheory_T_veryAmpleBy_descends_to_countable_subring
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_bc.hex_34.Thm_GlobalTheory_exists_countable_local_pid_subring
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_eb.hex_95.Thm_GlobalTheory_morphism_descends_to_subring
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GaloisDescent.contract_smul
attribute [local simp] GlobalTheory.GaloisDescent.mem_rationalPart
attribute [local simp] GlobalTheory.GaloisDescent.quotientEquivOfMapEq_tmul
attribute [local simp] GlobalTheory.GaloisDescent.rationalPart_baseChange
attribute [local simp] GlobalTheory.GaloisDescent.twist_id
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyCountableDescent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
namespace GlobalTheory.KeyCountableDescent
theorem _root_.solution (hL : Out.Laws) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsPrincipalIdealRing R]
    (P : Out.PolAV (Sp R)) : ∃ (R₁ : Subring R) (_ : IsLocalRing R₁) (_ : IsPrincipalIdealRing R₁) (P₁ : Out.PolAV (Sp R₁))
      (j : P.A.left ⟶ P₁.A.left), Countable R₁ ∧ IsGrpPullback P.A P₁.A (spMap R₁.subtype) j ∧
        LBIso P.L (P₁.L.pull j) ∧ P.g = P₁.g := by
  have := P.isAb.smooth
  obtain ⟨Hb, hH, m, s, hs⟩ := AbProj.isProjBy_of_isPullback P (IsPullback.id_horiz P.A.hom)
  obtain ⟨R₀, _, _, X₀, f₀, π, H₀, s₀, hc₀, -, -, -, hπ, hfl, hH₀, hs₀, -⟩ :=
    GlobalTheory.T.veryAmpleBy_descends_to_countable_subring R P.A.left P.A.hom Hb m s ∅ hH hs Set.countable_empty
  have hp₀ : AbLaw.IsProjBy f₀ := ⟨H₀, hH₀, m, s₀, hs₀⟩
  have hpr : IsProper f₀ := AbLaw.isProper_of_isProjBy R₀ X₀ f₀ hp₀
  have hfp : LocallyOfFinitePresentation f₀ := inferInstance
  let A₀ : Over (Sp R₀) := Over.mk f₀
  obtain ⟨π₂, hπ₂, a₁, a₂⟩ := exists_isPullback_prod (A := P.A) (A₀ := A₀) hπ
  have hpr₂ : IsProper (A₀ ⊗ A₀).hom := inferInstanceAs (IsProper (pullback.fst f₀ f₀ ≫ f₀))
  obtain ⟨Se, hSe⟩ := morphism_descends_to_subring R R₀ (Sp R) (Sp R₀) X₀ (𝟙 _) (𝟙 _) f₀ (spMap R₀.subtype)
    (η[P.A].left ≫ π) (IsPullback.id_vert _) (by
      have a : η[P.A].left ≫ P.A.hom = 𝟙 _ := Over.w η[P.A]
      rw [Category.assoc, hπ.w, ← Category.assoc, a]; simp)
  obtain ⟨Si, hSi⟩ := morphism_descends_to_subring R R₀ P.A.left X₀ X₀ P.A.hom f₀ f₀ π
    ((GrpObj.inv : P.A ⟶ P.A).left ≫ π) hπ (by rw [Category.assoc, hπ.w, ← Category.assoc, Over.w])
  obtain ⟨Sm, hSm⟩ := morphism_descends_to_subring R R₀ (P.A ⊗ P.A).left (A₀ ⊗ A₀).left X₀ (P.A ⊗ P.A).hom
    (A₀ ⊗ A₀).hom f₀ π₂ (μ[P.A].left ≫ π) hπ₂ (by rw [Category.assoc, hπ.w, ← Category.assoc, Over.w, hπ₂.w])
  obtain ⟨Sl, hSl⟩ := GlobalTheory.LBLimit.lb_descends_to_fg_subring R R₀ P.A.left X₀ P.A.hom f₀ π P.L hπ P.isLB
  obtain ⟨R₁, _, _, hc₁, hsub, -, hff⟩ := GlobalTheory.exists_countable_local_pid_subring R ((R₀ : Set R) ∪ ((Se : Set R) ∪ (Si ∪ (Sm ∪ Sl))))
    ((Set.countable_coe_iff.1 hc₀).union (Se.countable_toSet.union (Si.countable_toSet.union
      (Sm.countable_toSet.union Sl.countable_toSet))))
  simp only [Set.union_subset_iff] at hsub
  obtain ⟨h₀₁, be, bi, bm, bl⟩ := hsub
  have h01 : R₀ ≤ R₁ := h₀₁
  have hsp : spMap R₀.subtype = spMap R₁.subtype ≫ spMap (Subring.inclusion h01) := by
    show Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  obtain ⟨A₁, π₁, h₁⟩ : ∃ (A₁ : Over (Sp R₁)) (π₁ : A₁.left ⟶ X₀), IsPullback π₁ A₁.hom f₀ (spMap (Subring.inclusion h01)) :=
    ⟨Over.mk (pullback.snd _ _), pullback.fst _ _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨j, j₁, j₂⟩ : ∃ j : P.A.left ⟶ A₁.left, j ≫ π₁ = π ∧ j ≫ A₁.hom = P.A.hom ≫ spMap R₁.subtype :=
    ⟨h₁.lift π (P.A.hom ≫ spMap R₁.subtype) (by rw [hπ.w, Category.assoc, hsp]), h₁.lift_fst _ _ _, h₁.lift_snd _ _ _⟩
  have hj : IsPullback j P.A.hom A₁.hom (spMap R₁.subtype) := IsPullback.of_right (by rw [j₁, ← hsp]; exact hπ) j₂ h₁
  obtain ⟨ρ₂, hρ₂, b₁, b₂⟩ := exists_isPullback_prod (A := A₁) (A₀ := A₀) h₁
  obtain ⟨j', hj', c₁, c₂⟩ := exists_isPullback_prod hj
  have lft : ∀ (T : Over (Sp R)) (T₁ : Over (Sp R₁)) (k : T.left ⟶ T₁.left) (φ : T ⟶ P.A) (ψ : T₁.left ⟶ X₀),
      k ≫ T₁.hom = T.hom ≫ spMap R₁.subtype → k ≫ ψ = φ.left ≫ π →
      ψ ≫ f₀ = T₁.hom ≫ spMap (Subring.inclusion h01) → ∃ φ₁ : T₁ ⟶ A₁, φ.left ≫ j = k ≫ φ₁.left := by
    intro T T₁ k φ ψ hk e₁ e₂
    refine ⟨Over.homMk (h₁.lift ψ T₁.hom e₂) (h₁.lift_snd _ _ _), ?_⟩
    change _ = k ≫ h₁.lift ψ T₁.hom e₂
    apply h₁.hom_ext
    · rw [Category.assoc, j₁, Category.assoc, h₁.lift_fst, e₁]
    · rw [Category.assoc, j₂, Category.assoc, h₁.lift_snd, hk, ← Category.assoc, Over.w]
  obtain ⟨ψe, e₁, e₂⟩ := hSe R₁ h01 be (Sp R₁) (𝟙 _) (spMap (Subring.inclusion h01)) (spMap R₁.subtype)
    (IsPullback.id_vert _) hsp.symm (by simp)
  obtain ⟨e, he⟩ := lft (𝟙_ _) (𝟙_ _) (spMap R₁.subtype) η[P.A] ψe (by simp) e₁ (by simpa using e₂)
  obtain ⟨ψi, i₁, i₂⟩ := hSi R₁ h01 bi A₁.left A₁.hom π₁ j h₁ j₁ j₂
  obtain ⟨i, hi⟩ := lft P.A A₁ j GrpObj.inv ψi j₂ i₁ (i₂.trans h₁.w)
  obtain ⟨ψm, m₁, m₂⟩ := hSm R₁ h01 bm (A₁ ⊗ A₁).left (A₁ ⊗ A₁).hom ρ₂ j' hρ₂ (by
    apply pullback.hom_ext
    · change (j' ≫ ρ₂) ≫ (fst A₀ A₀).left = π₂ ≫ (fst A₀ A₀).left
      rw [Category.assoc, b₁, ← Category.assoc, c₁, Category.assoc, j₁, a₁]
    · change (j' ≫ ρ₂) ≫ (snd A₀ A₀).left = π₂ ≫ (snd A₀ A₀).left
      rw [Category.assoc, b₂, ← Category.assoc, c₂, Category.assoc, j₁, a₂]) hj'.w
  obtain ⟨mu, hmu⟩ := lft (P.A ⊗ P.A) (A₁ ⊗ A₁) j' μ[P.A] ψm hj'.w m₁ (m₂.trans hρ₂.w)
  obtain ⟨L₁, hL₁, hiso⟩ := hSl R₁ h01 bl A₁.left A₁.hom π₁ j h₁ j₁ j₂
  have : Flat A₁.hom := MorphismProperty.of_isPullback (P := @Flat) h₁ hfl
  have : IsProper A₁.hom := MorphismProperty.of_isPullback (P := @IsProper) h₁ hpr
  obtain ⟨_, hG⟩ := GlobalTheory.GrpDescent.grpObj_descends_faithfullyFlat R₁ R P.A A₁ j e mu i j' hj c₁ c₂ he hmu hi
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆⟩ := GlobalTheory.PolFlatDescent.polarisation_of_faithfullyFlat hL R₁ R P A₁ L₁ j
    (AbLaw.isProjBy_baseChange R₀ R₁ _ X₀ A₁.left f₀ π₁ A₁.hom h₁ hp₀) hL₁ hG hiso
  exact ⟨R₁, inferInstance, inferInstance, { A := A₁, isAb := p₁, g := P.g, smoothDim := p₂, L := L₁, isLB := hL₁, rigid := p₃, sym := p₄, ample := p₅, ktriv := p₆ }, j, hc₁, hG, hiso, rfl⟩
end GlobalTheory.KeyCountableDescent
