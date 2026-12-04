-- Prove2me | solution 1 for PositivityTheory.HtPt.Ce.expand_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:59:15.947708+00:00
-- url     : https://prove2.me/submissions/df7a7d90-bd36-4a25-a344-c8413869d428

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
import Theorems.hex_eb.hex_a5.Thm_PositivityTheory_HtPt_Ce_twist_single
import Theorems.hex_3c.hex_ac.Thm_PositivityTheory_HtPt_Ce_const_apply
import Theorems.hex_96.hex_a7.Thm_PositivityTheory_HtPt_Ce_value_map
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_2d.hex_02.Thm_GlobalTheory_TorusUnit_fromInt_single
import Theorems.hex_a7.hex_92.Thm_GlobalTheory_TorusUnit_map_prodPoint
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
include hc
namespace PositivityTheory.HtPt.Ce
theorem _root_.solution (R : CommRingCat.{0}) (φ : torusRing ZU X ⟶ R) (y : Spec R ⟶ Y.left) :
    ∃ u : Multiplicative X →* R, twist u ((expand y).hom ρ) =
      (expand (prodPoint φ y ≫ a)).hom ρ * (const X R).hom ((value φ y).hom ρ) := by
  let u : Multiplicative X →* R := φ.hom.toMonoidHom.comp (AddMonoidAlgebra.of ZU.{0} X)
  let σ : grpAlg X R ⟶ grpAlg X R := CommRingCat.ofHom (twist u).toRingHom
  have hσ : const X R ≫ σ = const X R := CommRingCat.hom_ext (twist u).comp_algebraMap
  have h1 := hc _ (fromInt X R) (φ ≫ const X R) (fromInt X R ≫ σ) (Spec.map (const X R) ≫ y) fun x => by
    change twist u ((fromInt X R).hom (single x 1)) = _ * (const X R).hom (φ.hom (single x 1))
    rw [fromInt_single, twist_single, const_apply, AddMonoidAlgebra.single_mul_single, add_zero]
    rfl
  have h2 := value_map σ (fromInt X R) (Spec.map (const X R) ≫ y) ρ
  rw [← Category.assoc, ← Spec.map_comp, hσ] at h2
  rw [h2, value_map, ← map_prodPoint, Category.assoc] at h1
  exact ⟨u, h1⟩
end PositivityTheory.HtPt.Ce
