-- Prove2me | solution 1 for GlobalTheory.ArcPull.IsFibreIso.zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:52:13.256927+00:00
-- url     : https://prove2.me/submissions/d85f70dc-390b-4c4a-849f-09905964b36b

import Mathlib
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Theorems.hex_cb.hex_db.Thm_GlobalTheory_ArcPull_one_proj
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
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
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable {hD} {κ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left} {κ' : (DegPre.BF D F).left ⟶ (DegPre.BF D' F).left}
  (hκ : IsFibreIso hD κ κ')
include hκ
namespace GlobalTheory.ArcPull
namespace IsFibreIso
theorem _root_.solution (hF : Compat φ F) : (DegPre.zF D' F).left ≫ κ = (DegPre.zF D F).left := by
  have z₁ : (DegPre.zF D F).left ≫ (CartesianMonoidalCategory.fst (TF (R := R) F) D.P.A).left = 𝟙 _ :=
    congrArg (fun q => q.left) (lift_fst (𝟙 (TF (R := R) F)) (1 : _ ⟶ D.P.A))
  have z₂ : (DegPre.zF D F).left ≫ (DegPre.prB D F).left = (1 : TF (R := R) F ⟶ D.P.A).left :=
    congrArg (fun q => q.left) (lift_snd (𝟙 (TF (R := R) F)) (1 : _ ⟶ D.P.A))
  have z₃ : (DegPre.zF D' F).left ≫ (CartesianMonoidalCategory.fst (TF (R := R') F) D'.P.A).left = 𝟙 _ :=
    congrArg (fun q => q.left) (lift_fst (𝟙 (TF (R := R') F)) (1 : _ ⟶ D'.P.A))
  have z₄ : (DegPre.zF D' F).left ≫ (DegPre.prB D' F).left = (1 : TF (R := R') F ⟶ D'.P.A).left :=
    congrArg (fun q => q.left) (lift_snd (𝟙 (TF (R := R') F)) (1 : _ ⟶ D'.P.A))
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hκ.fst).trans (z₃.trans z₁.symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hκ.snd.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) z₄).trans ((one_proj hD (T := TF (R := R) F) (T' := TF (R := R') F) (𝟙 _)
        (hF.base.trans (Category.id_comp _).symm)).trans ((Category.id_comp _).trans z₂.symm)))))
end IsFibreIso
end GlobalTheory.ArcPull
