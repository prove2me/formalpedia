-- Prove2me | solution 1 for PositivityTheory.Xgn.JetKernelRank.exists_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:11:48.645515+00:00
-- url     : https://prove2.me/submissions/fbbc8bbe-a6f9-4658-911e-54896589f690

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_5a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUnique
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
local notation "hm" φ:max => Formalism.L2.Pj.homAt (𝟙 (Sp _)) φ
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.JetKernelRank
noncomputable section
open Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.GermD TensorProduct
variable {k : Type} [Field k]
namespace PositivityTheory.Xgn.JetKernelRank
theorem _root_.solution {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {T : Over (Sp k)}
    (y : T ⟶ Ov k A) (ρ : T ⟶ Ov k B) : ∃ τ : T ⟶ Ov k (A ⊗[k] B),
      τ ≫ hm Algebra.TensorProduct.includeLeft = y ∧ τ ≫ hm Algebra.TensorProduct.includeRight = ρ := by
  have e₁ : y.left ≫ spMap (algebraMap k A) ≫ 𝟙 _ = T.hom := Over.w y
  have e₂ : ρ.left ≫ spMap (algebraMap k B) ≫ 𝟙 _ = T.hom := Over.w ρ
  rw [Category.comp_id] at e₁ e₂
  let l := pullback.lift y.left ρ.left (e₁.trans e₂.symm) ≫ (pullbackSpecIso k A B).hom
  have l₁ : l ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) = y.left := by
    rw [Category.assoc, pullbackSpecIso_hom_fst, pullback.lift_fst]
  have l₂ : l ≫ Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B))) = ρ.left := by
    rw [Category.assoc, pullbackSpecIso_hom_snd, pullback.lift_snd]
  refine ⟨Over.homMk l ?_, Over.OverMorphism.ext l₁, Over.OverMorphism.ext l₂⟩
  refine Eq.trans ?_ ((congrArg (· ≫ spMap (algebraMap k A)) l₁).trans e₁)
  have := Over.w (hm (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B))
  change _ ≫ _ ≫ 𝟙 _ = _ at this
  rw [Category.comp_id] at this
  exact (congrArg (l ≫ ·) this.symm).trans (Category.assoc _ _ _).symm
end PositivityTheory.Xgn.JetKernelRank
