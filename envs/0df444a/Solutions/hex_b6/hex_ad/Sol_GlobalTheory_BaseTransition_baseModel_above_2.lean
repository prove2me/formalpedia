-- Prove2me | solution 2 for GlobalTheory.BaseTransition.baseModel_above
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:02:24.631736+00:00
-- url     : https://prove2.me/submissions/577d0c24-6b2a-45e2-9e9e-1ded4a468ebf

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLiftOfDensePart
import Definitions.hex_6a.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescOfIsFiniteOfDensePartStatement
import Definitions.hex_3f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSemiAbelianTripleMapExtendingModelMapStatement
import Definitions.hex_80.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleSurjectiveLevelMapStatement
import Definitions.hex_e6.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUniqueStatement
import Definitions.hex_8e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientSubringDedekindCompatibleEmbedStatement
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientInclusionsEtaleOpenImmersionStatement
import Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DeeperLevelBaseModelFiniteOverShallower
import Theorems.hex_77.hex_57.Thm_GlobalTheory_BaseTransition_spMap_spMap
import Theorems.hex_28.hex_9d.Thm_GlobalTheory_BaseTransition_isProper_of_proj
import Theorems.hex_d9.hex_94.Thm_GlobalTheory_BaseTransition_isReduced_of_normal
import Theorems.hex_71.hex_15.Thm_GlobalTheory_BaseTransition_j_s
import Theorems.hex_c2.hex_59.Thm_GlobalTheory_BaseTransition_dense_part
import Theorems.hex_d4.hex_ae.Thm_GlobalTheory_BaseTransition_isReduced_open
import Theorems.hex_ba.hex_4b.Thm_GlobalTheory_BaseTransition_mono_spMap
import Theorems.hex_1c.hex_74.Thm_GlobalTheory_BaseTransition_ded
import Theorems.hex_b1.hex_25.Thm_GlobalTheory_BaseTransition_levComp_comp
import Theorems.hex_cb.hex_93.Thm_GlobalTheory_BaseTransition_fib_of_comp
import Theorems.hex_42.hex_a5.Thm_GlobalTheory_BaseTransition_fib_comp
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_BaseTransition_fib_of_surj
import Theorems.hex_f1.hex_fa.Thm_GlobalTheory_BaseTransition_isFinite_lift
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_98.hex_19.Thm_GlobalTheory_T_cmModelCoefficient_inclusions_etale_openImmersion
import Theorems.hex_8b.hex_0c.Thm_GlobalTheory_T_exists_desc_of_dense_preimmersion
import Theorems.hex_5f.hex_69.Thm_GlobalTheory_T_exists_finite_etale_surjective_levelMap
import Theorems.hex_12.hex_71.Thm_GlobalTheory_T_exists_semiAbelianTripleMap_extending_modelMap
import Theorems.hex_8c.hex_55.Thm_GlobalTheory_T_map_to_universalObject_unique
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_63.hex_fc.Thm_GlobalTheory_existsUnique_lift_of_densePart
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_92.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Model_j_s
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.BaseTransition
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.BaseTransition
theorem _root_.solution : (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → Out.Laws → Out.Laws2 → Out.Laws3 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (n N : ℕ) (T : Top Xo n N), ToroidalLevelCompatibility (H := H) (D := D) → ∀ (l₀ l₀' : Level H) (B : BaseModel T l₀) (B' : BaseModel T l₀'), 0 < n → (∃ e, N ∣ n ^ e) → l₀.Dvd l₀' → ∃ (b : RZ H (n * l₀.M) 1 →+* RZ H (n * l₀'.M) 1) (r : (Xo l₀').X ⟶ (Xo l₀).X) (ν : SABMap (Xo l₀').univ.t (Xo l₀).univ.t r), IsInc (RZ H (n * l₀.M) 1).subtype (RZ H (n * l₀'.M) 1).subtype b ∧ LevComp (Xo l₀').univ (Xo l₀).univ r ν ∧ Nonempty (B'.C.Above B.C b r ν) := by
  intro hR L₁ L₂ L₃ E _ _ _ H D Xo n N T hN l₀ l₀' B B' hn ⟨e, he⟩ hd
  have hM : 0 < l₀.M := lt_of_lt_of_le (by norm_num) l₀.three_le
  have hM' : 0 < l₀'.M := lt_of_lt_of_le (by norm_num) l₀'.three_le
  have hS : 0 < n * l₀.M := Nat.mul_pos hn hM
  have hS' : 0 < n * l₀'.M := Nat.mul_pos hn hM'
  have hN0 : 0 < N := B.A_eq ▸ B.l₁.A_pos
  have hSS : n * l₀.M ∣ n * l₀'.M := Nat.mul_dvd_mul_left n hd.1
  have he₀ : N ∣ (n * l₀.M) ^ e := he.trans (pow_dvd_pow_of_dvd (Dvd.intro _ rfl) e)
  have he₁ : N ∣ (n * l₀'.M) ^ e := he.trans (pow_dvd_pow_of_dvd (Dvd.intro _ rfl) e)
  obtain ⟨b, hb⟩ := (GlobalTheory.T.cmModelCoefficient_inclusions_etale_openImmersion E H _ _ 1 1 e hS' one_pos hSS dvd_rfl).1
  obtain ⟨b₁, hb₁⟩ := (GlobalTheory.T.cmModelCoefficient_inclusions_etale_openImmersion E H _ _ N N e hS' hN0 hSS dvd_rfl).1
  have hd₁ : B.l₁.Dvd B'.l₁ := ⟨by rw [B.M_eq, B'.M_eq]; exact hd.1, by rw [B.Mb_eq, B'.Mb_eq]; exact hd.2.1,
    by rw [B.A_eq, B'.A_eq]⟩
  have hdB : l₀.Dvd B.l₁ := ⟨by rw [B.M_eq], by rw [B.Mb_eq], by rw [B.A_one]; exact one_dvd _⟩
  have hdB' : l₀'.Dvd B'.l₁ := ⟨by rw [B'.M_eq], by rw [B'.Mb_eq], by rw [B'.A_one]; exact one_dvd _⟩
  obtain ⟨k, r, ν, hr, hk, hlev, -⟩ := GlobalTheory.T.exists_finite_etale_surjective_levelMap E H D Xo hN l₀ l₀' hd
  obtain ⟨k₁, r₁, ν₁, hr₁, hk₁, hlev₁, -⟩ := GlobalTheory.T.exists_finite_etale_surjective_levelMap E H D Xo hN B.l₁ B'.l₁ hd₁
  have dO := (ded l₀ _ e 1 B.A_one hS (one_dvd _)).2 B.β B.β_inc
  obtain ⟨ft', dO'⟩ := ded l₀' _ e 1 B'.A_one hS' (one_dvd _)
  replace dO' := dO' B'.β B'.β_inc
  have dO₁' := (ded B'.l₁ _ e N B'.A_eq hS' he₁).2 B'.β₁ B'.β₁_inc
  obtain ⟨ln', pre', fl', dom', qc'⟩ := dense_part B'.C dO'
  obtain ⟨ln₁', pre₁', fl₁', dom₁', qc₁'⟩ := dense_part B'.C₁ dO₁'
  have pr := isProper_of_proj B.C.proj
  have pr' := isProper_of_proj B'.C.proj
  have pr₁' := isProper_of_proj B'.C₁.proj
  have red' := isReduced_of_normal B'.C.normal
  have red₁' := isReduced_of_normal B'.C₁.normal

  have q₁ : k₁.comp B.β₁ = B'.β₁.comp b₁ := RingHom.ext fun x => Subtype.ext <|
    ((hk₁ _).trans (B.β₁_inc x)).trans ((B'.β₁_inc _).trans (hb₁ x)).symm
  have q₂ : b₁.comp B.b' = B'.b' := RingHom.ext fun x => Subtype.ext <|
    ((hb₁ _).trans (B.b'_inc x)).trans (B'.b'_inc x).symm
  have q₃ : b₁.comp B.b = B'.b.comp b := RingHom.ext fun x => Subtype.ext <|
    ((hb₁ _).trans (B.b_inc x)).trans ((B'.b_inc _).trans (hb x)).symm
  have q₄ : k.comp B.β = B'.β.comp b := RingHom.ext fun x => Subtype.ext <|
    ((hk _).trans (B.β_inc x)).trans ((B'.β_inc _).trans (hb x)).symm

  have ha : r₁ ≫ T.a B.l₁ B.A_eq = T.a B'.l₁ B'.A_eq := by
    refine (T.compat B.l₁ B'.l₁ B.A_eq B'.A_eq r₁ ν₁ k₁ hk₁ hr₁ fun x => ?_).1
    have := hlev₁.2 x
    rwa [B.A_eq, B'.A_eq, Nat.div_self hN0, pow_one] at this
  have w : B'.q ≫ T.s = (B'.C₁.s ≫ spMap b₁) ≫ spMap B.b' := by
    rw [B'.q_over, Category.assoc, spMap_spMap, q₂]
  have hrs₁ : r₁ ≫ B.C₁.j ≫ B.C₁.s = B'.C₁.j ≫ B'.C₁.s ≫ spMap b₁ := by
    rw [j_s, ← Category.assoc, hr₁, ← Category.assoc B'.C₁.j, j_s, Category.assoc, Category.assoc, spMap_spMap,
      spMap_spMap, q₁]
  have hrs : r ≫ B.C.j ≫ B.C.s = B'.C.j ≫ B'.C.s ≫ spMap b := by
    rw [j_s, ← Category.assoc, hr, ← Category.assoc B'.C.j, j_s, Category.assoc, Category.assoc, spMap_spMap,
      spMap_spMap, q₄]
  have qf := B.q_fin
  obtain ⟨h, ⟨h₁, h₂⟩, -⟩ := GlobalTheory.existsUnique_lift_of_densePart B'.C₁.X _ _ B.C₁.X B'.C₁.j B'.C₁.normal pre₁' fl₁'
    dom₁' qc₁' (pullback.lift B.q B.C₁.s B.q_over) (pullback.lift B'.q _ w) (r₁ ≫ B.C₁.j) inferInstance (by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, B.q_j, B'.q_j, ha]
      · simp only [Category.assoc, pullback.lift_snd, hrs₁])
  have hq : h ≫ B.q = B'.q := by
    have := congrArg (· ≫ pullback.fst _ _) h₂
    simpa only [Category.assoc, pullback.lift_fst] using this
  have hs : h ≫ B.C₁.s = B'.C₁.s ≫ spMap b₁ := by
    have := congrArg (· ≫ pullback.snd _ _) h₂
    simpa only [Category.assoc, pullback.lift_snd] using this
  have hf : (h ≫ B.above.π) ≫ B.C.s = B'.above.π ≫ B'.C.s ≫ spMap b := by
    rw [Category.assoc, B.above.π_over, ← Category.assoc, hs, ← Category.assoc, B'.above.π_over, Category.assoc,
      Category.assoc, spMap_spMap, spMap_spMap, q₃]

  have sq : r₁ ≫ B.r = B'.r ≫ r := by
    obtain ⟨m₁, hm₁⟩ := levComp_comp hdB hd₁ B.lev hlev₁
    obtain ⟨m₂, hm₂⟩ := levComp_comp hd hdB' hlev B'.lev
    refine (GlobalTheory.T.map_to_universalObject_unique L₁ L₂ L₃ E H D l₀ B'.l₁ (Xo l₀) _ _ _ _ (Xo B'.l₁).univ _ _ m₁ m₂
      (isReduced_open B'.C₁ dO₁') ?_ hm₁ hm₂).1
    have := mono_spMap dO
    rw [← cancel_mono (spMap B.β)]
    simp only [Category.assoc, ← j_s B.C]
    rw [hrs, ← Category.assoc B.r, ← B.above.j_comm, ← Category.assoc B'.r, ← B'.above.j_comm, Category.assoc,
      Category.assoc, ← hf, ← Category.assoc r₁, ← h₁]
    simp only [Category.assoc]

  have fin : ∀ {l : Level H} (B : BaseModel T l), IsFinite B.above.π := by
    intro l B
    have hS : 0 < n * l.M := Nat.mul_pos hn (lt_of_lt_of_le (by norm_num) l.three_le)
    have := (((GlobalTheory.T.cmModelCoefficient_inclusions_etale_openImmersion E H _ _ 1 N e hS hN0 dvd_rfl (one_dvd _)).2 B.b B.b_inc).1 rfl
      (he.trans (pow_dvd_pow_of_dvd (Dvd.intro _ rfl) e))).1
    have := B.above.fin
    rw [← pullback.lift_fst B.above.π B.C₁.s B.above.π_over]
    infer_instance
  have fπ := fin B
  have fπ' := fin B'
  have rs := B'.r_surj
  have sπ' : Surjective B'.above.π := by
    have : IsDominant (B'.C₁.j ≫ B'.above.π) := by rw [B'.above.j_comm]; infer_instance
    have : IsDominant B'.above.π := IsDominant.of_comp B'.C₁.j _
    exact surjective_of_isDominant_of_isClosed_range _ B'.above.π.isClosedMap.isClosed_range
  obtain ⟨f, hf₁, hf₂⟩ := GlobalTheory.T.exists_desc_of_dense_preimmersion _ _ _ _ _ _ B'.above.π B'.C₁.j B'.C.j B'.r (B'.C.s ≫ spMap b) B.C.s
    (h ≫ B.above.π) (r ≫ B.C.j) B'.C.normal red₁' fπ' sπ' rs dom₁' qc₁' pre' fl' dom' qc' inferInstance
    inferInstance B'.above.j_comm
    (by rw [← Category.assoc, h₁, Category.assoc, B.above.j_comm, ← Category.assoc, sq, Category.assoc]) hf
    (by rw [Category.assoc, hrs])
  have fo : f ≫ B.C.s = B'.C.s ≫ spMap b :=
    ext_of_isDominant B'.C.j (by rw [← Category.assoc, hf₁, Category.assoc, hrs])
  obtain ⟨mu, hmu⟩ := GlobalTheory.T.exists_semiAbelianTripleMap_extending_modelMap hR E H _ _ _ _ _ _ _ _ _ _ _ _ B.C B'.C r ν f dO' ft' (Xo l₀').univ.proper hf₁
  refine ⟨b, r, ν, hb, hlev, ⟨⟨f, fo, isFinite_lift _ _ _ _ fo ?_, mu, hf₁, hmu⟩⟩⟩
  have fq : ∀ z, (B'.q ⁻¹' {z}).Finite := by
    have := (((GlobalTheory.T.cmModelCoefficient_inclusions_etale_openImmersion E H n _ N N e hS' hN0 (Dvd.intro _ rfl) dvd_rfl).2 B'.b' B'.b'_inc).2 rfl).1
    have := B'.q_fin
    intro z
    rw [← pullback.lift_fst B'.q B'.C₁.s B'.q_over]
    exact Scheme.Hom.finite_preimage_singleton _ z
  exact fib_of_surj _ _ hf₂ (fib_comp _ _ (fib_of_comp _ _ hq fq) B.above.π.finite_preimage_singleton)
end GlobalTheory.BaseTransition
