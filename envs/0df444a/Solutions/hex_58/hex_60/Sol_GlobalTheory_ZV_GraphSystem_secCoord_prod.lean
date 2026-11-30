-- Prove2me | solution 1 for GlobalTheory.ZV.GraphSystem.secCoord_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:06:14.117566+00:00
-- url     : https://prove2.me/submissions/cf1804fe-6d69-4795-ba55-4fd5c5a01146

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
import Theorems.hex_ec.hex_a5.Thm_GlobalTheory_ZV_GraphSystem_secCoord_tens
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_18.hex_b2.Thm_GlobalTheory_ZM_RepBC_secCoord_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution {σ₁ σ₂ : Type} {th₁ : σ₁ → M₁.Sec} {th₂ : σ₂ → M₂.Sec} {R : Type} [CommRing R]
    {y : Sp R ⟶ Y} {v₁ : σ₁ → R} {v₂ : σ₂ → R} (h₁ : SecCoord M₁ th₁ (y ≫ a₁) v₁) (h₂ : SecCoord M₂ th₂ (y ≫ a₂) v₂) :
    SecCoord (tens (M₁.pull a₁) (M₂.pull a₂)) (fun i : σ₁ × σ₂ => prodSec a₁ a₂ (th₁ i.1) (th₂ i.2)) y
      (fun i => v₁ i.1 * v₂ i.2) :=
  secCoord_tens ((RepBC.secCoord_pull M₁ th₁ a₁ y v₁).2 h₁) ((RepBC.secCoord_pull M₂ th₂ a₂ y v₂).2 h₂)
end GlobalTheory.ZV.GraphSystem
