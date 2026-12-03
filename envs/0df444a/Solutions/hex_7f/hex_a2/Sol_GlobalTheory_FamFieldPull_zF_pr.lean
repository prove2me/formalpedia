-- Prove2me | solution 1 for GlobalTheory.FamFieldPull.zF_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:01:36.731845+00:00
-- url     : https://prove2.me/submissions/6e850567-7f02-4bdb-8d03-22a0ff94dec1

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Theorems.hex_a0.hex_c2.Thm_GlobalTheory_FamFieldPull_one_left_pr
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FamFieldPull
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') (F : Type) [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable (hT : (TF (R := R') F).hom ≫ specOf φ = (TF (R := R) F).hom)
  {Θ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left}
  (h₁ : Θ ≫ (fst (TF (R := R) F) D.P.A).left = (fst (TF (R := R') F) D'.P.A).left)
  (h₂ : Θ ≫ (DegPre.prB D F).left = (DegPre.prB D' F).left ≫ prA hD)
include hT h₁ h₂
namespace GlobalTheory.FamFieldPull
theorem _root_.solution : (DegPre.zF D' F).left ≫ Θ = (DegPre.zF D F).left := by
  have a₁ : (DegPre.zF D' F).left ≫ (fst (TF (R := R') F) D'.P.A).left = 𝟙 _ :=
    congrArg (fun q => q.left) (lift_fst _ _ : DegPre.zF D' F ≫ _ = _)
  have a₂ : (DegPre.zF D F).left ≫ (fst (TF (R := R) F) D.P.A).left = 𝟙 _ :=
    congrArg (fun q => q.left) (lift_fst _ _ : DegPre.zF D F ≫ _ = _)
  have b₁ : (DegPre.zF D' F).left ≫ (DegPre.prB D' F).left = (1 : TF (R := R') F ⟶ D'.P.A).left :=
    congrArg (fun q => q.left) (lift_snd _ _ : DegPre.zF D' F ≫ _ = _)
  have b₂ : (DegPre.zF D F).left ≫ (DegPre.prB D F).left = (1 : TF (R := R) F ⟶ D.P.A).left :=
    congrArg (fun q => q.left) (lift_snd _ _ : DegPre.zF D F ≫ _ = _)
  apply pullback.hom_ext
  · show (_ ≫ Θ) ≫ (fst (TF (R := R) F) D.P.A).left = _ ≫ (fst (TF (R := R) F) D.P.A).left
    rw [Category.assoc, h₁, a₁, a₂]; rfl
  · show (_ ≫ Θ) ≫ (DegPre.prB D F).left = _ ≫ (DegPre.prB D F).left
    rw [Category.assoc, h₂, b₂, ← Category.assoc, b₁]
    exact (one_left_pr hD (T' := TF (R := R') F) (T := TF (R := R) F) (𝟙 _)
      ((Category.id_comp _).trans hT.symm)).trans (Category.id_comp _)
end GlobalTheory.FamFieldPull
