-- Prove2me | solution 1 for GlobalTheory.AlgGroup.word_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:59:29.928969+00:00
-- url     : https://prove2.me/submissions/4f1b19a5-ce07-4f9b-9592-d66f5dcdab66

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_5f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsIsoOfIsClosedImmersionOfThickeningsOfIsProper
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_73.hex_81.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKernelVector
import Definitions.hex_91.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomEqOfThickeningPoints
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyPerfectSectionsComplexOfSmoothProj
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_9c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAbelianSchemeOfAbelianThickenings
import Theorems.hex_95.hex_34.Thm_GlobalTheory_AlgGroup_push_word
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open GlobalTheory GlobalTheory.AlgGroup
open GlobalTheory.AbLaw GlobalTheory.AbLaw.Seesaw
variable {R : Type} [CommRing R] {I : Ideal R}
  {Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} {B : Over (Spec (CommRingCat.of R))}
  {b : ∀ e, (Y e).left ⟶ B.left}
namespace GlobalTheory.AlgGroup
theorem _root_.solution {κ : Type} {S S₁ S₂ : Scheme.{0}} {B Z : Over S} {G₁ T₁ : Over S₁} {G₂ T₂ : Over S₂}
    [GrpObj G₁] [GrpObj G₂] {f₂ : S₂ ⟶ S} {t : S₁ ⟶ S₂} {β : G₁.left ⟶ G₂.left}
    (hβ : IsGrpPullback G₁ G₂ t β) {b₂ : G₂.left ⟶ B.left} {b₁ : G₁.left ⟶ B.left}
    (hb : IsPullback b₂ G₂.hom B.hom f₂) (hβb : β ≫ b₂ = b₁) {π₁ : T₁.left ⟶ Z.left} {π₂ : T₂.left ⟶ Z.left}
    {m : T₁.left ⟶ T₂.left} (h₁ : m ≫ π₂ = π₁) (h₂ : m ≫ T₂.hom = T₁.hom ≫ t) (p : κ → (Z ⟶ B))
    (x₁ : κ → (T₁ ⟶ G₁)) (x₂ : κ → (T₂ ⟶ G₂)) (hx₁ : ∀ i, π₁ ≫ (p i).left = (x₁ i).left ≫ b₁)
    (hx₂ : ∀ i, π₂ ≫ (p i).left = (x₂ i).left ≫ b₂) (w : FreeGroup κ) :
    m ≫ (FreeGroup.lift x₂ w).left = (FreeGroup.lift x₁ w).left ≫ β := by
  refine push_word hβ (Over.homMk m h₂) _ _ (fun i => hb.hom_ext ?_ ?_) w
  · change (m ≫ (x₂ i).left) ≫ b₂ = ((x₁ i).left ≫ β) ≫ b₂
    rw [Category.assoc, Category.assoc, hβb, ← hx₁, ← hx₂, ← h₁, Category.assoc]
  · rw [Category.assoc, Category.assoc, hβ.1.w, Over.w, Over.w, Over.w_assoc]
    rfl
end GlobalTheory.AlgGroup
