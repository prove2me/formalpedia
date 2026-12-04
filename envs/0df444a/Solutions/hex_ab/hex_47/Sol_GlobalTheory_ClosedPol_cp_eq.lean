-- Prove2me | solution 1 for GlobalTheory.ClosedPol.cp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:18:29.067668+00:00
-- url     : https://prove2.me/submissions/9a8c6f12-912d-4082-8eb7-2c1960a79555

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialLocal
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullbackKernelBaseChange
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapDescends
import Definitions.hex_37.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SurjectiveCubeBaseChange
import Definitions.hex_bd.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProperRelAmpleKTrivOfFieldExtension
import Definitions.hex_35.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolOfSecondQuotient
import Theorems.hex_35.hex_79.Thm_GlobalTheory_ClosedPol_gen_eq_of_val
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_5b.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ClosedPol
namespace GlobalTheory.ClosedPol
theorem _root_.solution (hG : GlobalFnsSt) {R : Type} [CommRing R] [IsDomain R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
    [IsCommMonObj G] [Flat G.hom] {A : Over (Spec (CommRingCat.of (FractionRing R)))} [GrpObj A]
    (hA : IsAbelianScheme A) (gen : (Over.pullback (jK R)).obj G ≅ A) {P P' : CP G} (h : P.L = P'.L) : P = P' := by
  obtain ⟨L, ⟨t, ht, c₁, c₂, c₃, c₄⟩, s, hs, s₁, s₂⟩ := P
  obtain ⟨L', ⟨t', ht', c₁', c₂', c₃', c₄'⟩, s', hs', s₁', s₂'⟩ := P'
  obtain rfl : L = L' := h
  have : Flat (G3 G).hom := by
    show Flat (pullback.fst G.hom (pullback.fst G.hom G.hom ≫ G.hom) ≫ G.hom)
    infer_instance
  obtain rfl : t = t' := by
    let e : Over.mk (jK R) ⟶ G3 G := lift 1 (lift 1 1)
    refine gen_eq_of_val L.isLB ht ht' (ValueForm.gen_unique_of_injective L.isLB (fun _ _ _ => rfl)
      (pullback.fst (G3 G).hom (jK R)) (ValueForm.app_generic_injective _) (pullback.snd _ _)
      (pullback.lift e.left (𝟙 _) ((Over.w e).trans (Category.id_comp _).symm)) (pullback.lift_snd _ _ _)
      (ValueForm.surjective_cube_baseChange hG _ hA gen) ht ht' (fun y J hJ => ?_) _ _)
    rw [pullback.lift_fst]
    exact ((isCub_cubV (T := Over.mk (jK R)) ⟨t, ht, c₁, c₂, c₃, c₄⟩ hJ).face 1 1).trans
      ((isCub_cubV (T := Over.mk (jK R)) ⟨t', ht', c₁', c₂', c₃', c₄'⟩ hJ).face 1 1).symm
  obtain rfl : s = s' := by
    let e : Over.mk (jK R) ⟶ G := 1
    have sj : Function.Surjective (pullback.snd G.hom (jK R)).appTop.hom := by
      have hw : gen.hom.left ≫ A.hom = pullback.snd G.hom (jK R) := Over.w gen.hom
      have : IsIso gen.hom.left := ((Over.forget _).mapIso gen).isIso_hom
      have : IsIso gen.hom.left.appTop := inferInstanceAs (IsIso (gen.hom.left.app ⊤))
      rw [← hw]
      exact surj_comp (ConcreteCategory.bijective_of_isIso gen.hom.left.appTop).2 (hG _ _ hA).2
    refine gen_eq_of_val L.isLB hs hs' (ValueForm.gen_unique_of_injective L.isLB (fun _ _ _ => rfl)
      (pullback.fst G.hom (jK R)) (ValueForm.app_generic_injective _) (pullback.snd _ _)
      (pullback.lift e.left (𝟙 _) ((Over.w e).trans (Category.id_comp _).symm)) (pullback.lift_snd _ _ _)
      sj hs hs' (fun y J hJ => ?_) _ _)
    rw [pullback.lift_fst]
    exact (CP.val_sym_one ⟨L, _, s, hs, s₁, s₂⟩ (T := Over.mk (jK R)) hJ).trans
      (CP.val_sym_one ⟨L, _, s', hs', s₁', s₂'⟩ (T := Over.mk (jK R)) hJ).symm
  rfl
end GlobalTheory.ClosedPol
