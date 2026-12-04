-- Prove2me | solution 1 for GlobalTheory.TUniq.idealOf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:57:14.332296+00:00
-- url     : https://prove2.me/submissions/6cec7e54-12ac-4062-84a3-6c58f466dcfb

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordOfRatio
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_e7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemIdealOfOfDense
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSchemeMapOfProjectiveCoordinates
import Definitions.hex_49.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalMultiplicationPullbackThetaEmbedding
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_29.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgClosedJoinOfMemRange
import Definitions.hex_fb.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfCompat
import Definitions.hex_f0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FixGeometricTorsion
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibres
import Theorems.hex_38.hex_3a.Thm_GlobalTheory_TUniq_exists_lift
import Theorems.hex_ee.hex_ef.Thm_GlobalTheory_TUniq_coord_agree
import Theorems.hex_07.hex_b2.Thm_GlobalTheory_TUniq_ProjRep_eval_of_mem_idealOf
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_62.hex_e0.Thm_GlobalTheory_ZM_DenseFib_mem_idealOf_of_dense
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_7c.hex_d5.Thm_GlobalTheory_ZM_ideals_homogeneous
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.TUniq
open ReciprocityTheory.ChartRestriction.G.Out
variable {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)} {S : Scheme.{0}} {s : S ⟶ Sp o}
namespace GlobalTheory.TUniq
theorem _root_.solution [IsReduced S] (h₁ : Laws) (h₂ : Laws2) {t t' : TObj g (N' ^ 2) J b s} {Sg : Set S} (hd : Dense Sg)
    (hg : GeoGood t t' Sg) {m : ℕ} (hm : m ∣ N') (ho : Odd m) {R : Type} [CommRing R] (x : Sp R ⟶ S)
    [IsOpenImmersion x] {σ σ'} (H : t.Emb m (Over.mk x) σ) (H' : t'.Emb m (Over.mk x) σ') :
    idealOf (fst (Over.mk x) t'.A).left _ σ' (𝟙 _) ≤ idealOf (fst (Over.mk x) t.A).left _ σ (𝟙 _) := by
  intro F hF
  rw [← MvPolynomial.sum_homogeneousComponent F]
  refine Ideal.sum_mem _ fun e _ => ?_
  have hF' := GlobalTheory.ZM.ideals_homogeneous.1 R _ _ _ _ _ σ' _ (LB.isLB_linComb t'.isLB _ _) F hF e
  have := t.ab.smooth
  have : Smooth (fst (Over.mk x) t.A).left := inferInstanceAs (Smooth (pullback.fst x t.A.hom))
  have : IsReduced (Over.mk x).left := isReduced_of_isOpenImmersion x
  refine GlobalTheory.ZM.DenseFib.mem_idealOf_of_dense R _ _ _ _ σ (x ⁻¹' Sg) _ e (GlobalTheory.isReduced_of_smooth_of_isReduced (fst (Over.mk x) t.A).left)
    inferInstance inferInstance (LB.isLB_linComb t.isLB _ _) (hd.preimage x.isOpenEmbedding.isOpenMap)
    (MvPolynomial.homogeneousComponent_isHomogeneous e F) fun K _ _ β y v hy hβ hv => ?_
  obtain ⟨Ω, _, _, i, su, u, ψ, ψ', a, a'⟩ := hg K (spMap β ≫ x) (by
    rintro _ ⟨q, rfl⟩
    exact hβ ⟨q, rfl⟩)
  have w : (spMap i ≫ y ≫ (snd (Over.mk x) t.A).left) ≫ t.A.hom = 𝟙 _ ≫ spMap i ≫ spMap β ≫ x := by
    rw [Category.id_comp, ← hy, Category.assoc, Category.assoc, Category.assoc, Over.w]
    exact congrArg (fun q => spMap i ≫ y ≫ q) (Over.w (fst (Over.mk x) t.A)).symm
  have z₁ := a.1.1.lift_fst _ _ w
  have z₂ := a.1.1.lift_snd _ _ w
  obtain ⟨y', c₁, c₂⟩ := exists_lift (A := t'.A) (T := Over.mk x) (spMap i ≫ spMap β) (a.1.1.lift _ _ w ≫ ψ') (by
    rw [Category.assoc _ ψ', a'.1.1.w, ← Category.assoc _ u.A.hom, z₂, Category.id_comp, Category.assoc]
    rfl)
  have hv' := coord_agree h₁ h₂ hm ho (inferInstanceAs (IsAffine (Spec _))) H H' a a' (spMap i ≫ spMap β)
    (Category.assoc _ _ _) (a.1.1.lift _ _ w) (y := spMap i ≫ y) (y' := y')
    (by rw [← Category.assoc _ u.A.hom, z₂, Category.id_comp, Category.assoc, hy])
    (by rw [z₁, Category.assoc]) (by rw [← Category.assoc _ u.A.hom, z₂, Category.id_comp, c₁]) c₂
    (Coord.baseChange hv i)
  have := ProjRep.eval_of_mem_idealOf hF' (β := i.comp β) (c₁.trans (spMap_comp _ _).symm) hv'
  apply i.injective
  rw [map_zero, MvPolynomial.eval₂_comp_left]
  exact this
end GlobalTheory.TUniq
