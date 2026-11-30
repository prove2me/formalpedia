-- Prove2me | solution 1 for GlobalTheory.Published.SemiAbelianHomExtension.Edge.concl_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:12:01.678745+00:00
-- url     : https://prove2.me/submissions/3e84c6ff-4360-4c55-8df7-8ed443905355

import Mathlib
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_30.hex_ff.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_IsSemiAbelianUnit
import Theorems.hex_46.hex_a8.Thm_GlobalTheory_Published_SemiAbelianHomExtension_Edge_concl_of_exists
import Theorems.hex_ce.hex_7c.Thm_GlobalTheory_ExtUnique_pullback_map_left_fst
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SemiAbelianHomExtension GlobalTheory.Published.SemiAbelianHomExtension.Edge
open GlobalTheory.ExtUnique
namespace GlobalTheory.Published.SemiAbelianHomExtension.Edge
theorem _root_.solution {S : Scheme.{0}} [AlgebraicGeometry.IsNoetherian S]
    (hS : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme S) (G H : Over S)
    [GrpObj G] [GrpObj H] (hG : IsSemiAbelian G) (hH : IsSemiAbelian H) : Concl ⊤ G H := by
  refine concl_of_exists hS ⊤ (by simp) G H hG hH fun f _ => ?_
  have : IsIso (⊤ : S.Opens).ι := inferInstanceAs (IsIso S.topIso.hom)
  refine ⟨Over.homMk (inv (pullback.fst G.hom (⊤ : S.Opens).ι) ≫ f.left ≫ pullback.fst H.hom (⊤ : S.Opens).ι) ?_,
    ?_⟩
  · rw [Category.assoc, Category.assoc, IsIso.inv_comp_eq, pullback.condition, pullback.condition,
      ← Category.assoc]
    exact congrArg (· ≫ (⊤ : S.Opens).ι) (Over.w f)
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · refine (pullback_map_left_fst _ _).trans ?_
      exact IsIso.hom_inv_id_assoc _ _
    · exact (Over.w _).trans (Over.w _).symm
end GlobalTheory.Published.SemiAbelianHomExtension.Edge
