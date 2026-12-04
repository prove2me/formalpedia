-- Prove2me | solution 1 for GlobalTheory.ThetaSectionTest.exists_nonzero_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:01:48.505751+00:00
-- url     : https://prove2.me/submissions/da266456-1e9f-4506-9130-ac1bace697fa

import Mathlib
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_3a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecBGeneratesOfIsUnit
import Definitions.hex_d4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecUnitClosedFibre
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_71.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsThetaOfNonunit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_2c.hex_ff.Thm_GlobalTheory_AmpleSpan_isUnit_gs_iff
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_6d.hex_c2.Thm_GlobalTheory_IndivisibleSection_exists_pull_chart
import Theorems.hex_e4.hex_df.Thm_GlobalTheory_IndivisibleSection_exists_pull_val
import Theorems.hex_61.hex_4c.Thm_GlobalTheory_IndivisibleSection_prod_fam_zero
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_03.hex_91.Thm_GlobalTheory_SectionBaseChange_mem_nonzeroLocus
import Theorems.hex_67.hex_7c.Thm_GlobalTheory_ThetaUnit_isUnit_gs_iff
import Theorems.hex_db.hex_42.Thm_GlobalTheory_ThetaUnit_isUnit_sval
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_19.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_DVR_eq_top_of_closedPoint_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_64.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_nonzeroLocus
import Theorems.hex_cd.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_isUnit_sval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaSectionTest
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.ThetaUnit
namespace GlobalTheory.ThetaSectionTest
theorem _root_.solution (hS : SecBaseChangeSt) {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] (D : DegPre R) :
    ∃ th : D.SecB 1 0, ∃ x, D.P.A.hom x = closedPoint R ∧ x ∈ nonzeroLocus th := by
  obtain ⟨U, hU, b, hb⟩ := hS (Spec (CommRingCat.of R)) D.P 1 le_rfl (closedPoint R)
  obtain rfl : U = ⊤ := eq_top_of_closedPoint_mem U hU
  let t : Spec (CommRingCat.of (ResidueField R)) ⟶ (overRes (T := baseOver (Spec (CommRingCat.of R))) ⊤).left :=
    spMap (residue R) ≫ (Spec (CommRingCat.of R)).topIso.inv
  have ht : t ≫ (overRes (T := baseOver (Spec (CommRingCat.of R))) ⊤).hom = spMap (residue R) := by
    show (spMap (residue R) ≫ (Spec (CommRingCat.of R)).topIso.inv) ≫ (Scheme.Opens.ι ⊤ ≫ 𝟙 _) = _
    rw [Category.comp_id, Category.assoc]
    exact (congrArg (spMap (residue R) ≫ ·) (Spec (CommRingCat.of R)).topIso.inv_hom_id).trans (Category.comp_id _)
  have pull : ∀ i, ∃ b' : LB.Sec (LPow D.P.A D.P.L (1 : ℕ) (baseAt t)),
      IsPullSec D.P.A D.P.L (1 : ℕ) (homAt t ▷ D.P.A) (whiskerRight_snd (homAt t) D.P.A) (b i) b' := fun i => by
    obtain ⟨s', hs'⟩ := exists_pull_chart (K := Fin 1) (b i) (homAt t ▷ D.P.A).left
      (fun _ => (snd (baseAt t) D.P.A).left)
      (fun _ => congrArg CommaMorphism.left (whiskerRight_snd (homAt t) D.P.A))
    exact ⟨s', fun j => hs' j _⟩
  choose b' hb' using pull
  obtain ⟨hli, -⟩ := hb _ t b' hb'
  have hq : Unique (Fin (1 ^ D.P.g)) := by rw [one_pow]; infer_instance
  have hnt : Nontrivial Γ((baseAt t).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (ResidueField R))).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have hne := hli.ne_zero hq.default
  obtain ⟨j, hj⟩ : ∃ j, (b' hq.default).f j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Subtype.ext (funext h))
  have := D.P.isAb.smooth
  have : IsReduced (baseAt t).left := inferInstanceAs (IsReduced (Spec (CommRingCat.of (ResidueField R))))
  have hr : IsReduced (baseAt t ⊗ D.P.A).left :=
    GlobalTheory.isReduced_of_smooth_of_isReduced (pullback.fst (baseAt t).hom D.P.A.hom)
  obtain ⟨y, hy⟩ : ∃ y, y ∈ (baseAt t ⊗ D.P.A).left.basicOpen ((b' hq.default).f j) := by
    by_contra h
    push Not at h
    exact hj ((basicOpen_eq_bot_iff _).1 (eq_bot_iff.2 fun y hy => (h y hy).elim))
  let W := overRes (T := baseOver (Spec (CommRingCat.of R))) ⊤
  let u : D.P.A ⟶ W := Over.homMk (D.P.A.hom ≫ (Spec (CommRingCat.of R)).topIso.inv) (by
    show (_ ≫ (Spec (CommRingCat.of R)).topIso.inv) ≫ (Scheme.Opens.ι ⊤ ≫ 𝟙 _) = _
    rw [Category.comp_id, Category.assoc]
    exact (congrArg (D.P.A.hom ≫ ·) (Spec (CommRingCat.of R)).topIso.inv_hom_id).trans (Category.comp_id _))
  have hmono : Mono W.hom := by
    show Mono (Scheme.Opens.ι ⊤ ≫ 𝟙 _)
    infer_instance
  have hu : snd (baseAt t) D.P.A ≫ lift u (𝟙 D.P.A) = homAt t ▷ D.P.A := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine Over.OverMorphism.ext ((cancel_mono W.hom).1 ?_)
      rw [Over.w, Over.w]
    · rw [Category.assoc, lift_snd, Category.comp_id]; exact (whiskerRight_snd (homAt t) D.P.A).symm
  obtain ⟨th, hth⟩ := exists_pull_val D.P.isLB (b hq.default) (lift u (𝟙 D.P.A)).left (φ' := D.famφB 0)
    (ε' := DegPre.famε 1) (fun U _ h => by
      rw [prod_fam_zero]
      have e : (lift u (𝟙 D.P.A)).left ≫ (snd W D.P.A).left = 𝟙 _ := congrArg CommaMorphism.left (lift_snd u (𝟙 D.P.A))
      simp only [Fin.prod_univ_one]
      erw [e]
      simp)
  refine ⟨th, (snd (baseAt t) D.P.A).left y, ?_, ?_⟩
  · have e : (snd (baseAt t) D.P.A).left ≫ D.P.A.hom = (fst (baseAt t) D.P.A).left ≫ spMap (residue R) := by
      rw [Over.w, ← ht]; exact (Over.w (fst (baseAt t) D.P.A)).symm
    refine (congrArg (fun q => q y) e).trans ?_
    exact PrimeSpectrum.comap_residue R _
  · obtain ⟨J, hJ⟩ := exists_good' D.P.isLB y
    have h₁ := hth _ (snd (baseAt t) D.P.A).left y J hJ
    have e : (snd (baseAt t) D.P.A).left ≫ (lift u (𝟙 D.P.A)).left = (homAt t ▷ D.P.A).left :=
      congrArg CommaMorphism.left hu
    rw [e] at h₁
    have hm : (homAt t ▷ D.P.A).left y ∈ nonzeroLocus (b hq.default) := by
      rw [hb' hq.default j, Scheme.basicOpen_res, ← Scheme.preimage_basicOpen] at hy
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨j, hy.2⟩
    have hu' := isUnit_sval (b hq.default) _ y hm hJ
    rw [← h₁] at hu'
    exact (SectionBaseChange.mem_nonzeroLocus th _).2 ⟨_, hJ.mem _ _, (isUnit_gs_iff _ y _ (hJ.mem _ _) _).1 hu'⟩
end GlobalTheory.ThetaSectionTest
