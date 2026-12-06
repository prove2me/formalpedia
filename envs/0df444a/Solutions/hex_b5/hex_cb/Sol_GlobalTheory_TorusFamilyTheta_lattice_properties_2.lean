-- Prove2me | solution 2 for GlobalTheory.TorusFamilyTheta.lattice_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:23:51.490893+00:00
-- url     : https://prove2.me/submissions/df2cbb0f-33fb-4dcc-a1d0-fda1c7b1e59b

import Mathlib
import Definitions.hex_25.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoordsExistsUnit
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
import Definitions.hex_39.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThEqClassicalThetaFunctionValues
import Definitions.hex_bb.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaHolomorphic
import Definitions.hex_b9.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeLineBundleAdjointIffHermFormAdjoint
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_f9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicThetaConstants
import Theorems.hex_ef.hex_fe.Thm_GlobalTheory_AbLaw_CubeAssembly_cube_gen
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_59.hex_8a.Thm_GlobalTheory_AnyAppellHumbert_isAH_properties
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_44.hex_3d.Thm_GlobalTheory_IsSymplecticBasis_bijective
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.IndefiniteRowSideFullHecke.ThetaCosetLabels GlobalTheory.ThetaObjCompare
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TorusFamilyTheta
namespace GlobalTheory.TorusFamilyTheta
theorem _root_.solution (P : Out.PolAV (Sp ℂ)) {La : Type} [AddCommGroup La] {Ef : LinearMap.BilinForm ℤ La}
    {χ : La → ℂ} {Q : La →+ (Fin P.g → ℂ)} (u : HolUnif P.A P.L P.g) {Hm : Matrix (Fin P.g) (Fin P.g) ℂ}
    {χ' : u.Λ → ℂ} (hQ : Function.Injective Q) (hΛ : ∀ z, z ∈ u.Λ ↔ ∃ l, z = Q l) (hA : u.IsAH Hm χ')
    (hχ : ∀ (l : La) (z : u.Λ), (z : Fin P.g → ℂ) = Q l → χ' z = χ l)
    (hE : ∀ l l', (hermForm Hm (Q l) (Q l')).im = (Ef l l' : ℝ)) :
    DiscreteTopology Q.range ∧ Submodule.span ℝ (Set.range Q) = ⊤ ∧ Function.Bijective Ef ∧
      (∀ x, χ x = 1 ∨ χ x = -1) ∧ ∀ x y, χ (x + y) = χ x * χ y * (-1) ^ Ef x y := by
  obtain ⟨E, hE', hb, h₁, h₂, -⟩ := AnyAppellHumbert.isAH_properties abelianSchemeLaws_all.1 abelianSchemeLaws_all.2
    (fun S P M hM => AbLaw.CubeAssembly.cube_gen S P M hM) thetaUnifAV_all P u Hm χ' hA
  have hr : Set.range Q = (u.Λ : Set (Fin P.g → ℂ)) := Set.ext fun z =>
    ⟨fun ⟨l, hl⟩ => (hΛ z).2 ⟨l, hl.symm⟩, fun hz => ((hΛ z).1 hz).imp fun _ => Eq.symm⟩
  let e : La ≃ₗ[ℤ] u.Λ := LinearEquiv.ofBijective
    (LinearMap.codRestrict u.Λ Q.toIntLinearMap fun l => (hΛ _).2 ⟨l, rfl⟩)
    ⟨fun x y h => hQ (congrArg Subtype.val h), fun z => ((hΛ z).1 z.2).imp fun _ h => Subtype.ext h.symm⟩
  have he : ∀ l, (e l : Fin P.g → ℂ) = Q l := fun _ => rfl
  have hEe : ∀ x y, E (e x) (e y) = Ef x y := fun x y => by
    apply Int.cast_injective (α := ℝ)
    rw [hE', he, he, hE]
  refine ⟨?_, hr ▸ u.full, ?_, fun x => hχ x _ (he x) ▸ h₁ (e x), fun x y => ?_⟩
  · have : DiscreteTopology (Set.range Q) := hr ▸ u.discrete
    exact this
  · have : ⇑Ef = e.dualMap ∘ E ∘ e := funext fun x => LinearMap.ext fun y => (hEe x y).symm
    rw [this]
    exact e.dualMap.bijective.comp (hb.comp e.bijective)
  · rw [← hχ _ _ (he (x + y)), ← hχ _ _ (he x), ← hχ _ _ (he y), map_add, h₂, hEe]
end GlobalTheory.TorusFamilyTheta
