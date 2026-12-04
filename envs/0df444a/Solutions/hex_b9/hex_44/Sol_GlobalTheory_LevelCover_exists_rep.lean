-- Prove2me | solution 1 for GlobalTheory.LevelCover.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:13:35.360132+00:00
-- url     : https://prove2.me/submissions/2eeb391a-1d3e-4f03-9ccf-5f16951983f9

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLevelCoverOfPowEqOne
import Theorems.hex_05.hex_af.Thm_GlobalTheory_LevelCover_exists_clopen_eq
import Theorems.hex_fe.hex_09.Thm_GlobalTheory_LevelCover_units_map_comp
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_24.hex_57.Thm_GlobalTheory_GrpTangent_finiteEtale_mulN_torsion
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_49.hex_03.Thm_GlobalTheory_LatticeTorsion_existsUnique_torsion
import Theorems.hex_76.hex_c0.Thm_GlobalTheory_LatticeTorsion_prop_powObj
import Theorems.hex_cf.hex_06.Thm_GlobalTheory_PairingLocus_exists_clopen_eq
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_f8.hex_7c.Thm_GlobalTheory_exists_clopen_weilIs_iff
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_65.hex_26.Thm_P2M_GlobalTheory_LatticeTorsion_torsion__pow_eq_one_04fd1c95385b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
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
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.LevelCover
variable {S : Scheme.{0}}
namespace GlobalTheory.LevelCover
theorem _root_.solution (hL : Out.Laws) (P : Out.PolAV S) (g N' : ℕ) (c : Γ(S, ⊤)ˣ)
    (Q : Fin (2 * g) → (Out.baseOver S ⟶ P.A)) (hN : 0 < N') (hu : IsUnit ((N' ^ 2 : ℕ) : Γ(S, ⊤)))
    (hc : c ^ (N' ^ 2) = 1) (hQ : ∀ i, Q i ^ N' = 1) :
    ∃ (Z : Over S) (p : Fin (2 * g) → (Z ⟶ P.A)), IsFinite Z.hom ∧ Etale Z.hom ∧
      (∀ (T : Over S) (h : T ⟶ Z), Good P g N' c Q T (fun i => h ≫ p i)) ∧
      ∀ (T : Over S) (p' : Fin (2 * g) → (T ⟶ P.A)), Good P g N' c Q T p' → ∃! h : T ⟶ Z, ∀ i, h ≫ p i = p' i := by
  have := P.isAb.comm
  obtain ⟨-, hfin, het⟩ := GrpTangent.finiteEtale_mulN_torsion P.A (hG := P.isAb) hu
  let Z := Out.powObj (torsion P.A (N' ^ 2)) (2 * g)
  have zf : IsFinite Z.hom := LatticeTorsion.prop_powObj @IsFinite _ hfin _
  have ze : Etale Z.hom := LatticeTorsion.prop_powObj @Etale _ het _
  let x : Fin (2 * g) → (Z ⟶ P.A) := fun i => Out.powPr (torsion P.A (N' ^ 2)) i ≫ torsion.ι P.A (N' ^ 2)
  have hx : ∀ i, x i ^ (N' ^ 2) = 1 := fun i => by
    rw [← MonObj.comp_pow, LatticeTorsion.torsionι_pow_eq_one, MonObj.comp_one]
  have hx' : ∀ {T : Over S} (h : T ⟶ Z) i, (h ≫ x i) ^ (N' ^ 2) = 1 := fun h i => by
    rw [← MonObj.comp_pow, hx, MonObj.comp_one]
  have uZ : IsUnit ((N' ^ 2 : ℕ) : Γ(Z.left, ⊤)) := by simpa using hu.map Z.hom.appTop.hom
  choose U hU hU' using fun i => exists_clopen_eq P.A P.isAb (N' ^ 2) hu (x i ^ N') (toBaseOver Z ≫ Q i)
    (by rw [← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow])
    (by rw [← MonObj.comp_pow, sq, pow_mul, hQ, one_pow, MonObj.comp_one])
  choose V hV hV' using fun i j => exists_clopen_weilIs_iff hL S P (N' ^ 2) Z (x i) (x j)
    (Units.map Z.hom.appTop.hom.toMonoidHom c ^ Out.stdSymp g i j) (pow_pos hN 2) uZ (hx i) (hx j)
    (by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← map_pow, hc, map_one, one_zpow])
  have cl : IsClopen ((⋂ i, (U i : Set Z.left)) ∩ ⋂ i, ⋂ j, (V i j : Set Z.left)) :=
    (isClopen_iInter_of_finite fun i => ⟨hU i, (U i).isOpen⟩).inter
      (isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j => ⟨hV i j, (V i j).isOpen⟩)
  let W : Z.left.Opens := ⟨_, cl.isOpen⟩
  have key : ∀ (T : Over S) (h : T ⟶ Z), Good P g N' c Q T (fun i => h ≫ x i) ↔ Set.range h.left ⊆ W := by
    intro T h
    have e₁ : h ≫ toBaseOver Z = toBaseOver T := Over.OverMorphism.ext (Over.w h)
    have e₂ : ∀ m : ℤ, Units.map h.left.appTop.hom.toMonoidHom (Units.map Z.hom.appTop.hom.toMonoidHom c ^ m) =
        Units.map T.hom.appTop.hom.toMonoidHom c ^ m := fun m => by
      rw [map_zpow, units_map_comp, Over.w]
    refine Iff.trans (and_iff_right (hx' h)) ?_
    show _ ↔ _ ⊆ (⋂ i, (U i : Set Z.left)) ∩ ⋂ i, ⋂ j, (V i j : Set Z.left)
    rw [Set.subset_inter_iff, Set.subset_iInter_iff, Set.subset_iInter_iff]
    refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
    · rw [← hU', MonObj.comp_pow, ← e₁, Category.assoc]
    · rw [Set.subset_iInter_iff]
      refine forall_congr' fun j => ?_
      rw [← hV', e₂]
  have ci : IsClosedImmersion W.ι := .of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact cl.isClosed)
  let w : Over.mk (W.ι ≫ Z.hom) ⟶ Z := Over.homMk W.ι rfl
  refine ⟨Over.mk (W.ι ≫ Z.hom), fun i => w ≫ x i, inferInstanceAs (IsFinite (W.ι ≫ Z.hom)),
    inferInstanceAs (Etale (W.ι ≫ Z.hom)), fun T h => ?_, fun T p' hp => ?_⟩
  · simp only [← Category.assoc]
    refine (key T (h ≫ w)).2 ?_
    rintro _ ⟨t, rfl⟩
    exact (h.left t).2
  · choose y hy hyu using fun i => LatticeTorsion.existsUnique_torsion P.A (N' ^ 2) (p' i) (hp.1 i)
    let h : T ⟶ Z := (Out.powIsLimit (torsion P.A (N' ^ 2)) (2 * g)).lift (Fan.mk T y)
    have hh : ∀ i, h ≫ Out.powPr (torsion P.A (N' ^ 2)) i = y i := fun i =>
      (Out.powIsLimit (torsion P.A (N' ^ 2)) (2 * g)).fac (Fan.mk T y) ⟨i⟩
    have hp' : ∀ i, h ≫ x i = p' i := fun i => by rw [← hy i, ← hh i, Category.assoc]
    have hr : Set.range h.left ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      exact (key T h).1 (by rw [funext hp']; exact hp)
    let k : T ⟶ Over.mk (W.ι ≫ Z.hom) := Over.homMk (IsOpenImmersion.lift W.ι h.left hr) (by
      show _ ≫ W.ι ≫ Z.hom = _
      rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w])
    have hk : k ≫ w = h := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    refine ⟨k, fun i => by rw [← Category.assoc, hk, hp'], fun k' hk' => ?_⟩
    have : k' ≫ w = h := by
      refine (Out.powIsLimit (torsion P.A (N' ^ 2)) (2 * g)).hom_ext fun ⟨i⟩ => ?_
      refine (hyu i _ ?_).trans (hh i).symm
      exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (hk' i))
    apply Over.OverMorphism.ext
    rw [← cancel_mono W.ι]
    exact congrArg (·.left) (this.trans hk.symm)
end GlobalTheory.LevelCover
