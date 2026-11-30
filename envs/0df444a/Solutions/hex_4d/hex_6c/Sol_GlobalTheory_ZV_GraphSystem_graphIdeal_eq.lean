-- Prove2me | solution 1 for GlobalTheory.ZV.GraphSystem.graphIdeal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:18:09.968732+00:00
-- url     : https://prove2.me/submissions/fe85a948-fefc-4d39-b966-5b86481eef22

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_24.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemSubringOfLocalInverse
import Theorems.hex_74.hex_56.Thm_GlobalTheory_ZV_GraphSystem_exists_secCoord_local
import Theorems.hex_58.hex_60.Thm_GlobalTheory_ZV_GraphSystem_secCoord_prod
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_29.hex_9f.Thm_GlobalTheory_ZM_Coord_scale
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_ZV_MapDeg_unique
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.ZV GlobalTheory.ZV.GraphSystem
open GlobalTheory.CechPic GlobalTheory.EndOnTorsion GlobalTheory.AmpleSpan
variable {X Y Z : Scheme.{0}}
variable {X₁ X₂ : Scheme.{0}} {M₁ : LB X₁} {M₂ : LB X₂} (a₁ : Y ⟶ X₁) (a₂ : Y ⟶ X₂)
namespace GlobalTheory.ZV.GraphSystem
theorem _root_.solution {K σ₁ σ₂ : Type} [CommRing K] (s : Y ⟶ Sp K) (h₁ : M₁.IsLB) (h₂ : M₂.IsLB)
    (th₁ : σ₁ → M₁.Sec) (th₂ : σ₂ → M₂.Sec) :
    graphIdeal s M₁ th₁ a₁ M₂ th₂ a₂ = idealOf s (tens (M₁.pull a₁) (M₂.pull a₂))
      (fun i : σ₁ × σ₂ => prodSec a₁ a₂ (th₁ i.1) (th₂ i.2)) (𝟙 Y) := by
  ext F
  simp only [graphIdeal, idealOf, Ideal.mem_iInf, RingHom.mem_ker, Category.comp_id]
  constructor
  · rintro h R _ β y v ⟨hy, hv⟩
    refine eq_zero_of_localization _ fun J hJ => ?_
    let φ := algebraMap R (Localization.AtPrime J)
    obtain ⟨v₁, e₁⟩ := exists_secCoord_local h₁ th₁ ((spMap φ ≫ y) ≫ a₁)
    obtain ⟨v₂, e₂⟩ := exists_secCoord_local h₂ th₂ ((spMap φ ≫ y) ≫ a₂)
    obtain ⟨u, hu⟩ := Coord.unique (isLB_tens (pull_isLB h₁ a₁) (pull_isLB h₂ a₂)) (secCoord_prod a₁ a₂ e₁ e₂)
      (Coord.baseChange hv φ)
    have := h _ _ (φ.comp β) (spMap φ ≫ y) _ v₂ ⟨by rw [Category.assoc, hy, ← spMap_comp], Coord.scale e₁ u, e₂⟩
    refine Eq.trans ?_ this
    refine (MvPolynomial.map_eval₂Hom β v φ F).trans ?_
    congr 2
    funext i
    rw [hu, _root_.mul_assoc]
  · rintro h R _ β y v₁ v₂ ⟨hy, e₁, e₂⟩
    exact h R _ β y _ ⟨hy, secCoord_prod a₁ a₂ e₁ e₂⟩
end GlobalTheory.ZV.GraphSystem
