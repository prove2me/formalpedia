-- Prove2me | solution 1 for GlobalTheory.SepPoints.exists_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:54:21.976388+00:00
-- url     : https://prove2.me/submissions/c99944fe-31fe-4245-92f5-e0428b8e2d03

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_46.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_87.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueSecEqMulGen
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SepPoints
variable {X Y : Scheme.{0}}
namespace GlobalTheory.SepPoints
theorem _root_.solution (W : X.Opens) (f g : Γ(X, W))
    (hg : ∀ x ∈ W, IsLeftRegular (gs (𝟙 X) x W g))
    (h : ∀ x ∈ W, gs (𝟙 X) x W g ∣ gs (𝟙 X) x W f) :
    ∃ q : Γ(X, W), ∀ x ∈ W, gs (𝟙 X) x W f = gs (𝟙 X) x W g * gs (𝟙 X) x W q := by
  have loc : ∀ x : W, ∃ (U : X.Opens) (_ : U ≤ W) (_ : x.1 ∈ U) (q : Γ(X, U)),
      ∀ y ∈ U, gs (𝟙 X) y W f = gs (𝟙 X) y W g * gs (𝟙 X) y U q := by
    rintro ⟨x, hx⟩
    obtain ⟨t, ht⟩ := h x hx
    obtain ⟨U, hU, q, rfl⟩ := X.presheaf.exists_germ_eq t
    have hm : x ∈ W ⊓ U := ⟨hx, hU⟩
    have e : gs (𝟙 X) x (W ⊓ U) ((X.presheaf.map (homOfLE inf_le_left).op).hom f) =
        gs (𝟙 X) x (W ⊓ U) ((X.presheaf.map (homOfLE inf_le_left).op).hom g *
          (X.presheaf.map (homOfLE inf_le_right).op).hom q) := by
      rw [gs_res _ x _ hm, gs_mul _ x _ hm, gs_res _ x _ hm, gs_res _ x _ hm, ht, gs_eq _ x U hU]
      rfl
    rw [gs_eq _ x _ hm, gs_eq _ x _ hm] at e
    obtain ⟨U', hU', i₁, i₂, e'⟩ := X.presheaf.germ_eq x hm hm _ _ e
    have le : U' ≤ W ⊓ U := i₁.le
    refine ⟨U', le.trans inf_le_left, hU',
      (X.presheaf.map (homOfLE (le.trans inf_le_right)).op).hom q, fun y hy => ?_⟩
    have e'' := congrArg (gs (𝟙 X) y U') e'
    have k := (gs_res (𝟙 X) y le hy _).symm.trans (e''.trans (gs_res (𝟙 X) y le hy _))
    have hy' : (𝟙 X : X ⟶ X) y ∈ W ⊓ U := le hy
    have k' : gs (𝟙 X) y (W ⊓ U) ((X.presheaf.map (homOfLE inf_le_left).op).hom f) =
        gs (𝟙 X) y (W ⊓ U) ((X.presheaf.map (homOfLE inf_le_left).op).hom g *
          (X.presheaf.map (homOfLE inf_le_right).op).hom q) := k
    rw [gs_res _ y _ hy', gs_mul _ y _ hy', gs_res _ y _ hy', gs_res _ y _ hy'] at k'
    rw [k', gs_res _ y _ hy]
  choose U hU hx q hq using loc
  obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' U W (fun i => homOfLE (hU i))
    (fun x hx' => Opens.mem_iSup.2 ⟨⟨x, hx'⟩, hx _⟩) q (fun i j => fn_ext (V := U i ⊓ U j) fun y hy =>
      (gs_res (𝟙 X) y inf_le_left hy _).trans ((hg y (hU i hy.1)
        ((hq i y hy.1).symm.trans (hq j y hy.2))).trans (gs_res (𝟙 X) y inf_le_right hy _).symm))
  refine ⟨s, fun y hy => (hq ⟨y, hy⟩ y (hx _)).trans (congrArg _ ?_)⟩
  exact (congrArg (gs (𝟙 X) y _) (hs ⟨y, hy⟩)).symm.trans (gs_res (𝟙 X) y (hU ⟨y, hy⟩) (hx _) s)
end GlobalTheory.SepPoints
