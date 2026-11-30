-- Prove2me | solution 1 for GlobalTheory.ArcPull.exists_isFibreIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:15:47.878284+00:00
-- url     : https://prove2.me/submissions/f97aab4b-56a7-423e-b6dc-62c000b8f209

import Mathlib
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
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
namespace GlobalTheory.ArcPull
theorem _root_.solution (hF : Compat φ F) : ∃ κ κ', IsFibreIso hD (F := F) κ κ' := by
  have gp := (pull_grp hD).1
  have c' : (fst (TF (R := R') F) D'.P.A).left ≫ (TF (R := R') F).hom = (DegPre.prB D' F).left ≫ D'.P.A.hom :=
    pullback.condition
  have c : (fst (TF (R := R) F) D.P.A).left ≫ (TF (R := R) F).hom = (DegPre.prB D F).left ≫ D.P.A.hom :=
    pullback.condition
  obtain ⟨κ, k₁, k₂⟩ : ∃ κ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left,
      κ ≫ (fst (TF (R := R) F) D.P.A).left = (fst (TF (R := R') F) D'.P.A).left ∧
      κ ≫ (DegPre.prB D F).left = (DegPre.prB D' F).left ≫ proj hD :=
    ⟨pullback.lift (fst (TF (R := R') F) D'.P.A).left ((DegPre.prB D' F).left ≫ proj hD)
      ((congrArg (_ ≫ ·) hF.base.symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) c').trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) gp.w.symm).trans (Category.assoc _ _ _).symm))))),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨b, b₁, b₂⟩ : ∃ b : (DegPre.BF D F).left ⟶ D'.P.A.left, b ≫ proj hD = (DegPre.prB D F).left ∧
      b ≫ D'.P.A.hom = (fst (TF (R := R) F) D.P.A).left ≫ (TF (R := R') F).hom :=
    ⟨gp.lift (DegPre.prB D F).left ((fst (TF (R := R) F) D.P.A).left ≫ (TF (R := R') F).hom)
      (c.symm.trans ((congrArg (_ ≫ ·) hF.base.symm).trans (Category.assoc _ _ _).symm)), gp.lift_fst _ _ _,
      gp.lift_snd _ _ _⟩
  obtain ⟨κ', l₁, l₂⟩ : ∃ κ' : (DegPre.BF D F).left ⟶ (DegPre.BF D' F).left,
      κ' ≫ (fst (TF (R := R') F) D'.P.A).left = (fst (TF (R := R) F) D.P.A).left ∧ κ' ≫ (DegPre.prB D' F).left = b :=
    ⟨pullback.lift (fst (TF (R := R) F) D.P.A).left b b₂.symm, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  refine ⟨κ, κ', k₁, k₂.symm, pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (κ' ≫ ·) k₁).trans (l₁.trans (Category.id_comp _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (κ' ≫ ·) k₂).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) l₂).trans (b₁.trans (Category.id_comp _).symm))))
  · exact (Category.assoc _ _ _).trans ((congrArg (κ ≫ ·) l₁).trans (k₁.trans (Category.id_comp _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (κ ≫ ·) l₂).trans (Eq.trans (gp.hom_ext ?_ ?_) (Category.id_comp _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (κ ≫ ·) b₁).trans k₂)
    · exact (Category.assoc _ _ _).trans ((congrArg (κ ≫ ·) b₂).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) k₁).trans c')))
end GlobalTheory.ArcPull
