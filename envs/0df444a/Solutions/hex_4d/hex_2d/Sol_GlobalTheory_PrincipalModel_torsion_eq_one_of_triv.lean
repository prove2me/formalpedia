-- Prove2me | solution 1 for GlobalTheory.PrincipalModel.torsion_eq_one_of_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:29:25.127543+00:00
-- url     : https://prove2.me/submissions/3560e445-0ba6-4717-aec1-520b3b765758

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_04.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIntermediateFieldOfPowEqOne
import Definitions.hex_2d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOneLeft
import Definitions.hex_36.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOfGen
import Definitions.hex_cc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OverPointsExtOfInjective
import Definitions.hex_f7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqOneOfPowEqOneOfLocalHom
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_11.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqOneOfTranslDiffTrivialModel
import Theorems.hex_d6.hex_03.Thm_GlobalTheory_PrincipalModel_exists_valuationSubring
import Theorems.hex_3f.hex_60.Thm_GlobalTheory_PrincipalModel_exists_embedding
import Theorems.hex_b9.hex_d2.Thm_GlobalTheory_PrincipalModel_triv_comp
import Theorems.hex_91.hex_c5.Thm_GlobalTheory_PrincipalModel_cubWeil_generic
import Theorems.hex_55.hex_3a.Thm_GlobalTheory_PrincipalModel_eq_one_of_cubWeil
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_bd.hex_61.Thm_GlobalTheory_exists_finite_extension_torsion_lift
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_c3.hex_35.Thm_GlobalTheory_over_points_ext_of_injective
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZM
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PrincipalModel
open GlobalTheory.UU GlobalTheory.AbLaw
namespace GlobalTheory.PrincipalModel
theorem _root_.solution : Laws → Laws2 → ∀ (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K] (P : PolAV (Sp K)) (B : Over (Sp V)) [GrpObj B] [IsCommMonObj B] (M : GlobalTheory.UU.CP B) (φ : P.A.left ⟶ B.left), IsAbelianScheme B → IsGrpPullback P.A B (spMap (algebraMap V K)) φ → LBIso P.L (M.L.L.pull φ) → IsAdicComplete (IsLocalRing.maximalIdeal V) V → ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (f : V →+* Ω), IsLocalHom f → ∀ n : ℕ, (n : Ω) ≠ 0 → ∀ x : Over.mk (spMap f) ⟶ B, x ^ n = 1 → GlobalTheory.AbLaw.Triv (translDiff B M.L.L x) → x = 1 := by
  intro hL _ V K _ _ _ _ _ _ P B _ _ M φ hB hp hi _ Ω _ _ f hf n hn x hx ht
  have := hB.smooth
  have := hB.proper
  have hnV : IsUnit (n : V) := isUnit_of_map_unit f _ (by rw [map_natCast]; exact hn.isUnit)
  obtain ⟨W, _, _, _, _, _, f', _, inj, _, _, hf', lifts⟩ := GlobalTheory.exists_finite_extension_torsion_lift hL.unramExt V B n
    hnV Ω f hf {x} (fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hx)
  obtain ⟨X, hX, hXx⟩ := lifts x (Finset.mem_singleton_self x)
  obtain ⟨ψ, hψ, eψ⟩ := exists_embedding V K W inj
  obtain ⟨O, j, k, _, a, g, hj, _, e⟩ := exists_valuationSubring ψ f'
  have sp : ∀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (u : A →+* B) (v : B →+* C),
      spMap (v.comp u) = spMap v ≫ spMap u := fun u v => by
    rw [spMap, CommRingCat.ofHom_comp, Spec.map_comp]
  let TW : Over (Sp V) := Over.mk (spMap (algebraMap V W))
  let TO : Over (Sp V) := Over.mk (spMap j ≫ spMap (algebraMap V W))
  let σ : TO ⟶ TW := Over.homMk (spMap j) rfl
  let ρk : Over.mk (spMap a ≫ spMap f) ⟶ TO := Over.homMk (spMap g) (by
    show spMap g ≫ spMap j ≫ spMap (algebraMap V W) = spMap a ≫ spMap f
    rw [← sp, ← sp, ← sp, ← RingHom.comp_assoc, ← e, RingHom.comp_assoc, hf'])
  let ρF : Over.mk (spMap (algebraMap K (AlgebraicClosure K)) ≫ spMap (algebraMap V K)) ⟶ TO :=
    Over.homMk (spMap (algebraMap O (AlgebraicClosure K))) (by
      show spMap (algebraMap O (AlgebraicClosure K)) ≫ spMap j ≫ spMap (algebraMap V W) =
        spMap (algebraMap K (AlgebraicClosure K)) ≫ spMap (algebraMap V K)
      rw [← sp, ← sp, ← sp, ← RingHom.comp_assoc, hj, eψ])
  let τ : Over.mk (spMap a ≫ spMap f) ⟶ Over.mk (spMap f) := Over.homMk (spMap a) rfl
  have hτ : τ ≫ x = ρk ≫ σ ≫ X := Over.OverMorphism.ext (by
    show spMap a ≫ x.left = spMap g ≫ spMap j ≫ X.left
    rw [← hXx, ← Category.assoc, ← Category.assoc, ← sp, ← sp, e])
  have hσ : (σ ≫ X) ^ n = 1 := by rw [← MonObj.comp_pow, hX, MonObj.comp_one]
  have hnO : IsUnit (n : O) := by simpa using hnV.map (j.comp (algebraMap V W))
  have key : ρF ≫ σ ≫ X = 1 := eq_one_of_cubWeil hL P hB M.c hp hi _
    (by simpa using (hnO.map (algebraMap O (AlgebraicClosure K))).ne_zero) _
    (by rw [← MonObj.comp_pow, hσ, MonObj.comp_one])
    (cubWeil_generic hL.globalFns hB M.c g hnO (σ ≫ X) hσ ρk rfl ρF rfl (hτ ▸ triv_comp x τ ht))
  have hX1 : X = 1 := by
    refine over_points_ext_of_injective _ B W _ ψ hψ _ _ _ ?_
    have e₁ : (ρF ≫ σ) ≫ X = (ρF ≫ σ) ≫ 1 := by rw [Category.assoc, key, MonObj.comp_one]
    have e₂ : (spMap (algebraMap O (AlgebraicClosure K)) ≫ spMap j) ≫ X.left =
        (spMap (algebraMap O (AlgebraicClosure K)) ≫ spMap j) ≫ (1 : TW ⟶ B).left := congrArg (fun q => q.left) e₁
    rw [← sp, hj] at e₂
    exact e₂
  let ρ : Over.mk (spMap f) ⟶ TW := Over.homMk (spMap f') (by
    show spMap f' ≫ spMap (algebraMap V W) = spMap f
    rw [← sp, hf'])
  have : x = ρ ≫ X := Over.OverMorphism.ext hXx.symm
  rw [this, hX1]
  exact MonObj.comp_one _
end GlobalTheory.PrincipalModel
