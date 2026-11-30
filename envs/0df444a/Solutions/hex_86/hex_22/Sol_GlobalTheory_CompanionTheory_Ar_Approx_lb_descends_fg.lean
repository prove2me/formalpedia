-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Approx.lb_descends_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:53:10.970491+00:00
-- url     : https://prove2.me/submissions/ecbe595f-5584-45ee-ac0b-793a81a226ab

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_c6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRefinementOfIsLimit
import Definitions.hex_05.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_LineBundleSpreadsOut
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_9d.hex_04.Thm_GlobalTheory_LBLimit_lb_descends_to_fg_subring
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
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
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Approx
namespace GlobalTheory.CompanionTheory.Ar.Approx
theorem _root_.solution : ∀ (k V : Type) [CommRing k] [CommRing V] [Algebra k V] (X₀ X : Scheme.{0}) (p₀ : X₀ ⟶ Sp k) (p : X ⟶ Sp V) (φ : X ⟶ X₀), QuasiCompact p₀ → IsSeparated p₀ → IsPullback φ p p₀ (spMap (algebraMap k V)) → ∀ L : LB X, L.IsLB → ∃ R : Subalgebra k V, R.FG ∧ ∃ M : LB (pullback p₀ (spMap (algebraMap k R))), M.IsLB ∧ ∀ σ : X ⟶ pullback p₀ (spMap (algebraMap k R)), σ ≫ pullback.fst _ _ = φ → σ ≫ pullback.snd _ _ = p ≫ spMap R.val.toRingHom → LBIso L (M.pull σ) := by
  intro k V _ _ _ X₀ X p₀ p φ hqc hsep hpb L hL
  haveI := hqc
  haveI := hsep
  have hcompS : ∀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
      (g : B →+* C), spMap (g.comp f) = spMap g ≫ spMap f := by
    intro A B C _ _ _ f g
    simp only [spMap, CommRingCat.ofHom_comp, AlgebraicGeometry.Spec.map_comp]
  obtain ⟨R₀, ι₀, hι₀c, hR₀⟩ : ∃ (R₀ : Subring V) (ι₀ : k →+* R₀),
      R₀.subtype.comp ι₀ = algebraMap k V ∧ ∀ x ∈ R₀, ∃ a, algebraMap k V a = x :=
    ⟨(algebraMap k V).range, (algebraMap k V).rangeRestrict, by ext a; rfl,
      fun x hx => RingHom.mem_range.mp hx⟩
  haveI : QuasiSeparated p₀ := inferInstance
  haveI : QuasiCompact (pullback.snd p₀ (spMap ι₀)) := inferInstance
  haveI : QuasiSeparated (pullback.snd p₀ (spMap ι₀)) := inferInstance
  have hw0 : φ ≫ p₀ = (p ≫ spMap R₀.subtype) ≫ spMap ι₀ := by
    rw [Category.assoc, ← hcompS, hι₀c]; exact hpb.w
  obtain ⟨π, hπ1, hπ2⟩ : ∃ π : X ⟶ pullback p₀ (spMap ι₀),
      π ≫ pullback.fst _ _ = φ ∧ π ≫ pullback.snd _ _ = p ≫ spMap R₀.subtype :=
    ⟨pullback.lift φ _ hw0, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hright : IsPullback (pullback.fst p₀ (spMap ι₀)) (pullback.snd p₀ (spMap ι₀)) p₀
      (spMap ι₀) := IsPullback.of_hasPullback _ _
  have hleft : IsPullback π p (pullback.snd p₀ (spMap ι₀)) (spMap R₀.subtype) := by
    refine IsPullback.of_right ?_ hπ2 hright
    rw [hπ1, ← hcompS, hι₀c]; exact hpb
  obtain ⟨S, hS⟩ := GlobalTheory.LBLimit.lb_descends_to_fg_subring V R₀ X (pullback p₀ (spMap ι₀)) p
    (pullback.snd p₀ (spMap ι₀)) π L hleft hL
  obtain ⟨R, hRfg, hSR⟩ : ∃ R : Subalgebra k V, R.FG ∧ (S : Set V) ⊆ R :=
    ⟨_, Subalgebra.fg_adjoin_finset S, Algebra.subset_adjoin⟩
  refine ⟨R, hRfg, ?_⟩
  have h : R₀ ≤ R.toSubring := by
    intro x hx
    obtain ⟨a, rfl⟩ := hR₀ x hx
    exact R.algebraMap_mem a
  have hcR : R.val.toRingHom.comp (algebraMap k R) = algebraMap k V := by
    ext a; rfl
  have hw1 : φ ≫ p₀ = (p ≫ spMap R.val.toRingHom) ≫ spMap (algebraMap k R) := by
    rw [Category.assoc, ← hcompS, hcR]; exact hpb.w
  have hinc : (Subring.inclusion h).comp ι₀ = (algebraMap k R : k →+* R) := by
    ext a
    have := RingHom.congr_fun hι₀c a
    simpa using this
  have hw2 : pullback.fst p₀ (spMap (algebraMap k R)) ≫ p₀ =
      (pullback.snd p₀ (spMap (algebraMap k R)) ≫ spMap (Subring.inclusion h)) ≫
        spMap ι₀ := by
    rw [Category.assoc, ← hcompS, hinc]; exact pullback.condition
  obtain ⟨π₁, hπ₁1, hπ₁2⟩ : ∃ π₁ : pullback p₀ (spMap (algebraMap k R)) ⟶ pullback p₀ (spMap ι₀),
      π₁ ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      π₁ ≫ pullback.snd _ _ =
        pullback.snd p₀ (spMap (algebraMap k R)) ≫ spMap (Subring.inclusion h) :=
    ⟨pullback.lift _ _ hw2, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hpb1 : IsPullback π₁ (pullback.snd p₀ (spMap (algebraMap k R)))
      (pullback.snd p₀ (spMap ι₀)) (spMap (Subring.inclusion h)) := by
    refine IsPullback.of_right ?_ hπ₁2 hright
    rw [hπ₁1, ← hcompS, hinc]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨σ₀, hσ₀1, hσ₀2⟩ : ∃ σ₀ : X ⟶ pullback p₀ (spMap (algebraMap k R)),
      σ₀ ≫ pullback.fst _ _ = φ ∧ σ₀ ≫ pullback.snd _ _ = p ≫ spMap R.val.toRingHom :=
    ⟨pullback.lift φ _ hw1, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hsub : spMap R.val.toRingHom ≫ spMap (Subring.inclusion h) = spMap R₀.subtype := by
    rw [← hcompS]
    exact congrArg spMap (RingHom.ext fun x => rfl)
  have hj1 : σ₀ ≫ π₁ = π := by
    apply pullback.hom_ext
    · rw [Category.assoc, hπ₁1, hσ₀1, hπ1]
    · rw [Category.assoc, hπ₁2, ← Category.assoc, hσ₀2, Category.assoc, hsub, hπ2]
  obtain ⟨M, hM, hLM⟩ := hS R.toSubring h hSR _ _ π₁ σ₀ hpb1 hj1 hσ₀2
  refine ⟨M, hM, fun σ h1 h2 => ?_⟩
  have hσ : σ = σ₀ := pullback.hom_ext (h1.trans hσ₀1.symm) (h2.trans hσ₀2.symm)
  subst hσ
  exact hLM
end GlobalTheory.CompanionTheory.Ar.Approx
