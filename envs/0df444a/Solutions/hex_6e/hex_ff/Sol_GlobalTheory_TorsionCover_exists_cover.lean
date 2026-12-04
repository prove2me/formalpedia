-- Prove2me | solution 1 for GlobalTheory.TorsionCover.exists_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:51.166535+00:00
-- url     : https://prove2.me/submissions/9ebd0007-1a88-42c5-b050-3b835e1ceeee

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_bb.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteEtaleCoverConstantTorsion
import Theorems.hex_64.hex_16.Thm_GlobalTheory_TorsionCover_exists_free
import Theorems.hex_90.hex_2e.Thm_GlobalTheory_TorsionCover_hom_pow_eq_one
import Theorems.hex_98.hex_bd.Thm_GlobalTheory_TorsionCover_natCast_ne_zero
import Theorems.hex_ef.hex_ea.Thm_GlobalTheory_TorsionCover_card_torsion
import Theorems.hex_77.hex_85.Thm_GlobalTheory_TorsionCover_comp_comb
import Theorems.hex_36.hex_8c.Thm_GlobalTheory_TorsionCover_exists_clopen_eq_one
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_24.hex_57.Thm_GlobalTheory_GrpTangent_finiteEtale_mulN_torsion
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_49.hex_03.Thm_GlobalTheory_LatticeTorsion_existsUnique_torsion
import Theorems.hex_76.hex_c0.Thm_GlobalTheory_LatticeTorsion_prop_powObj
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_65.hex_26.Thm_P2M_GlobalTheory_LatticeTorsion_torsion__pow_eq_one_04fd1c95385b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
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
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.TorsionCover
variable {S : Scheme.{0}}
namespace GlobalTheory.TorsionCover
theorem _root_.solution (A : Over S) [GrpObj A] [IsCommMonObj A] {g n : ℕ} [NeZero n] (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) (hn : IsUnit (n : Γ(S, ⊤))) :
    ∃ (W : Over S) (j : Multiplicative (Fin (2 * g) → ZMod n) →* (W ⟶ A)),
      IsFinite W.hom ∧ Etale W.hom ∧ Surjective W.hom ∧
      ∀ (T : Over S) (z : T ⟶ W), Nonempty T.left → ∀ c, z ≫ j c = 1 → c = 1 := by
  obtain ⟨-, hfin, het⟩ := GrpTangent.finiteEtale_mulN_torsion A hn
  let Z := Out.powObj (torsion A n) (2 * g)
  have hZ₁ : IsFinite Z.hom := LatticeTorsion.prop_powObj @IsFinite _ hfin _
  have hZ₂ : Etale Z.hom := LatticeTorsion.prop_powObj @Etale _ het _
  let x : Fin (2 * g) → (Z ⟶ A) := fun i => Out.powPr (torsion A n) i ≫ torsion.ι A n
  have hx : ∀ i, x i ^ n = 1 := fun i => by
    rw [← MonObj.comp_pow, LatticeTorsion.torsionι_pow_eq_one, MonObj.comp_one]
  let j₀ := combHom x hx
  choose C hC hCz using fun c => exists_clopen_eq_one A hA hn (j₀ c) (hom_pow_eq_one j₀ c)
  have hU : IsClopen (⋂ c, ⋂ _ : c ≠ 1, (C c)ᶜ) :=
    isClopen_iInter_of_finite fun c => isClopen_iInter_of_finite fun _ => (hC c).compl
  let U : Z.left.Opens := ⟨_, hU.isOpen⟩
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]; exact hU.isClosed)
  let u : Over.mk (U.ι ≫ Z.hom) ⟶ Z := Over.homMk U.ι rfl
  refine ⟨Over.mk (U.ι ≫ Z.hom), (preHom u).comp j₀, inferInstanceAs (IsFinite (U.ι ≫ Z.hom)),
    inferInstanceAs (Etale (U.ι ≫ Z.hom)), ⟨fun s => ?_⟩, fun T z ⟨p⟩ c hc => ?_⟩
  · let k := AlgebraicClosure (S.residueField s)
    let t : Sp k ⟶ S := spMap (algebraMap (S.residueField s) k) ≫ S.fromSpecResidueField s
    obtain ⟨v, hv, hfree⟩ := exists_free (G := Over.mk t ⟶ A) (r := 2 * g) (NeZero.ne n) fun d hd =>
      card_torsion A hA hg t (by
        obtain ⟨e, he⟩ := hd
        have := natCast_ne_zero hn t
        rw [he, Nat.cast_mul] at this
        exact left_ne_zero_of_mul this)
    choose y hy _ using fun i => LatticeTorsion.existsUnique_torsion A n (v i) (hv i)
    let h : Over.mk t ⟶ Z := (Out.powIsLimit (torsion A n) (2 * g)).lift (Fan.mk _ y)
    have hh : ∀ i, h ≫ x i = v i := fun i => by
      have : h ≫ Out.powPr (torsion A n) i = y i :=
        (Out.powIsLimit (torsion A n) (2 * g)).fac (Fan.mk _ y) ⟨i⟩
      rw [← hy i, ← this]
      exact (Category.assoc _ _ _).symm
    obtain ⟨w⟩ : Nonempty (Sp k) := inferInstance
    have hw : h.left w ∈ U := Set.mem_iInter.2 fun c => Set.mem_iInter.2 fun hc hm => hc <| by
      have h1 : h ≫ j₀ c = 1 := (hCz c _ h).2 (by
        rintro _ ⟨w', rfl⟩
        rwa [Subsingleton.elim (α := Sp k) w' w])
      have h2 := (comp_comb h x _).symm.trans h1
      simp only [hh] at h2
      exact Multiplicative.toAdd.injective (hfree _ h2)
    refine ⟨⟨h.left w, hw⟩, ?_⟩
    have h3 : t w = s := by
      have : t w ∈ Set.range (S.fromSpecResidueField s) := ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
      rwa [Scheme.range_fromSpecResidueField] at this
    refine Eq.trans ?_ h3
    have h4 : h.left ≫ Z.hom = t := Over.w h
    exact (Scheme.Hom.comp_apply U.ι Z.hom _).trans ((Scheme.Hom.comp_apply h.left Z.hom w).symm.trans
      (congrArg (fun f : Sp k ⟶ S => f w) h4))
  · by_contra h1
    have h2 := (hCz c T (z ≫ u)).1 ((Category.assoc _ _ _).trans hc) ⟨p, rfl⟩
    have h3 : (z ≫ u).left p ∈ U := by
      have : (z ≫ u).left p ∈ Set.range U.ι := ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
      rwa [Scheme.Opens.range_ι] at this
    exact Set.mem_iInter.1 (Set.mem_iInter.1 h3 c) h1 h2
end GlobalTheory.TorsionCover
