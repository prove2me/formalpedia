-- Prove2me | solution 1 for PositivityTheory.HtPt.Ce.cobound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:43:33.686352+00:00
-- url     : https://prove2.me/submissions/6a7c881d-e8e1-4dda-9339-e3fc62896400

import Definitions.hex_4d.hex_29.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1PointPowerExpand
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_5b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelStatement
import Definitions.hex_cc.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrD
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_7e.hex_fe.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdLB
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_89.hex_97.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdLocal
import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Mathlib
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_e6.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_FnOfComp
import Definitions.hex_6d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueCharacterOfMul
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_7f.hex_2e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsPullbackWhisker
import Theorems.hex_ff.hex_ba.Thm_PositivityTheory_HtPt_Ce_evA_comp
import Theorems.hex_ba.hex_98.Thm_PositivityTheory_HtPt_Ce_evA_ext
import Theorems.hex_c9.hex_99.Thm_PositivityTheory_HtPt_Ce_exists_glob
import Theorems.hex_2f.hex_4e.Thm_PositivityTheory_HtPt_Ce_mem_span_of
import Theorems.hex_6f.hex_e6.Thm_PositivityTheory_HtPt_Ce_value_eq
import Theorems.hex_01.hex_8b.Thm_PositivityTheory_HtPt_Ce_evA_sq
import Theorems.hex_66.hex_c2.Thm_PositivityTheory_HtPt_Ce_coeff_mem
import Theorems.hex_c1.hex_c6.Thm_PositivityTheory_HtPt_Ce_coeff_cocycle
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_28.hex_28.Thm_GlobalTheory_TorusUnit_expand_map
import Theorems.hex_fe.hex_1b.Thm_GlobalTheory_TorusUnit_isPullback_prod
import Theorems.hex_dd.hex_80.Thm_GlobalTheory_TorusUnit_prodPoint_fst
import Theorems.hex_86.hex_ab.Thm_GlobalTheory_TorusUnit_prodPoint_snd
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ce
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusUnit
open AddMonoidAlgebra (single)
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {Y : Over S}
variable (a : (splitTorus S X ⊗ Y).left ⟶ Y.left) (δ : Γ(Y.left, ⊤)) (hδ : δ * δ = 0)
    (ha : ∀ (R : CommRingCat.{0}) (φ : torusRing ZU X ⟶ R) (y : Spec R ⟶ Y.left),
      (evA (prodPoint φ y ≫ a)).hom δ = (evA y).hom δ)
    (ρ : Γ((splitTorus S X ⊗ Y).left, ⊤))
    (h0 : ∀ (R : CommRingCat.{0}) (φ : torusRing ZU X ⟶ R) (y : Spec R ⟶ Y.left), (evA y).hom δ = 0 →
      (value φ y).hom ρ = 1)
    (hc : ∀ (R : CommRingCat.{0}) (φ φ' ψ : torusRing ZU X ⟶ R) (y : Spec R ⟶ Y.left),
      (∀ x : X, ψ.hom (single x 1) = φ.hom (single x 1) * φ'.hom (single x 1)) →
      (value ψ y).hom ρ = (value φ (prodPoint φ' y ≫ a)).hom ρ * (value φ' y).hom ρ)
include hδ ha h0 hc
namespace PositivityTheory.HtPt.Ce
theorem _root_.solution :
    ∃ u : Γ(Y.left, ⊤)ˣ, (snd (splitTorus S X) Y).left.appTop.hom u.val = a.appTop.hom u.val * ρ := by
  obtain ⟨f, hf⟩ := exists_glob (Y := Y.left) (fun R y => ((expand (X := X) y).hom ρ - 1).coeff 0) fun R R' g y => by
    rw [expand_map, ← AddMonoidAlgebra.coeff_mapRingHom, map_sub, map_one]
  have hf0 : ∀ (R : CommRingCat.{0}) (y : Spec R ⟶ Y.left), ∃ c, (evA y).hom f = (evA y).hom δ * c := fun R y => by
    rw [hf]
    exact coeff_mem δ ρ h0 R y
  have hff : f * f = 0 := evA_ext fun R y => by
    obtain ⟨c, h⟩ := hf0 R y
    rw [map_mul, h, map_zero]
    linear_combination c * c * evA_sq δ hδ R y
  have key : ∀ (R : CommRingCat.{0}) (φ : torusRing ZU X ⟶ R) (y : Spec R ⟶ Y.left),
      (evA y).hom f = (evA (prodPoint φ y ≫ a)).hom f + ((value φ y).hom ρ - 1) := fun R φ y => by
    rw [hf, hf]
    exact coeff_cocycle a δ hδ ha ρ h0 hc R φ y
  have fin : (snd (splitTorus S X) Y).left.appTop.hom (1 + f) = a.appTop.hom (1 + f) * ρ := by
    refine evA_ext fun R p => ?_
    obtain ⟨φ, y, rfl⟩ : ∃ φ y, p = prodPoint φ y :=
      ⟨Spec.preimage (p ≫ (fst (splitTorus S X) Y).left ≫ Rosenlicht.torusFst S X), p ≫ (snd (splitTorus S X) Y).left,
        (isPullback_prod X Y).hom_ext (by rw [prodPoint_fst, Spec.map_preimage]) (by rw [prodPoint_snd])⟩
    obtain ⟨c, h3⟩ := hf0 R (prodPoint φ y ≫ a)
    obtain ⟨c', h4⟩ := mem_span_of φ y δ ρ h0
    rw [map_mul, ← evA_comp, ← evA_comp, prodPoint_snd, map_add, map_add, map_one, map_one, key R φ y, ← value_eq,
      h3, h4, ha]
    linear_combination (-c * c') * evA_sq δ hδ R y
  exact ⟨⟨1 + f, 1 - f, by linear_combination -hff, by linear_combination -hff⟩, fin⟩
end PositivityTheory.HtPt.Ce
