-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieSeq.exists_charAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:06:01.48395+00:00
-- url     : https://prove2.me/submissions/7210f5a6-ffb7-46d7-95b4-ebebfe79a0a9

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_40.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QQuasiCompact
import Definitions.hex_0e.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermLieBasisStatement
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_ce.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFunctorialMap
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_91.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModelStatement
import Definitions.hex_f0.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothQ
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_Torus2GammaBijective
import Definitions.hex_df.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLattice
import Theorems.hex_fd.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_exists_diagMap
import Theorems.hex_14.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_diagMap_injective
import Theorems.hex_0d.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_LieSeq_isMonHom_of_comp
import Theorems.hex_84.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_mul
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_Diag_diagMap_injective
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieSeq
variable {k : Type} [Field k] {G B : Over (Sp k)} [GrpObj G] [GrpObj B] {Ch : Type} [AddCommGroup Ch]
open GlobalTheory.Diag
namespace GlobalTheory.CompanionTheory.Ar.LieSeq
theorem _root_.solution [TwoUniqueSums Ch] (i : splitTorus (Sp k) Ch ⟶ G) (q : G ⟶ B) [IsMonHom i] [IsMonHom q]
    (ker : IsPullback i (toUnit _) q (η : 𝟙_ _ ⟶ B)) {O : Type} [CommRing O]
    (act : O → (G ⟶ G)) (actB : O → (B ⟶ B)) (hm : ∀ a, IsMonHom (act a)) (hmB : ∀ a, IsMonHom (actB a))
    (h1 : act 1 = 𝟙 G) (hmul : ∀ a b, act (a * b) = act a ≫ act b) (hadd : ∀ a b, act (a + b) = act a * act b)
    (hq : ∀ a, act a ≫ q = q ≫ actB a) :
    ∃ h : O →+* AddMonoid.End Ch, ∀ a, diagMap (Sp k) (h a : Ch →+ Ch) ≫ i = i ≫ act a := by
  have hinj : ∀ {T : Over (Sp k)} {a b : T ⟶ splitTorus (Sp k) Ch}, a ≫ i = b ≫ i → a = b :=
    fun e => ker.hom_ext e (toUnit_unique _ _)
  have ex : ∀ a, ∃ u : Ch →+ Ch, diagMap (Sp k) u ≫ i = i ≫ act a := by
    intro a
    haveI := hm a
    haveI := hmB a
    have e : (i ≫ act a) ≫ q = toUnit _ ≫ η := by
      rw [Category.assoc, hq, ← Category.assoc, ker.w, Category.assoc, IsMonHom.one_hom]
    let t := ker.lift (i ≫ act a) (toUnit _) (by rw [e])
    have ht : t ≫ i = i ≫ act a := ker.lift_fst _ _ _
    haveI : IsMonHom t := isMonHom_of_comp i hinj t (i ≫ act a) ht
    obtain ⟨u, hu⟩ := exists_diagMap t
    exact ⟨u, by rw [← hu, ht]⟩
  choose A hA using ex
  have one : A 1 = AddMonoidHom.id Ch := by
    apply diagMap_injective (k := k)
    apply hinj
    rw [hA, h1, diagMap_id, Category.comp_id, Category.id_comp]
  have mul : ∀ a b, A (a * b) = (A a).comp (A b) := by
    intro a b
    apply diagMap_injective (k := k)
    apply hinj
    rw [hA, diagMap_comp, Category.assoc, hA, ← Category.assoc, hA, hmul, Category.assoc]
  have add : ∀ a b, A (a + b) = A a + A b := by
    intro a b
    apply diagMap_injective (k := k)
    apply hinj
    haveI : ∀ a, IsMonHom (act a) := hm
    rw [hA, diagMap_add, MonObj.mul_comp, hA, hA, hadd, MonObj.comp_mul]
  exact ⟨RingHom.mk' ⟨⟨A, one⟩, mul⟩ add, hA⟩
end GlobalTheory.CompanionTheory.Ar.LieSeq
