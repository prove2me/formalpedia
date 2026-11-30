-- Prove2me | solution 1 for GlobalTheory.Published.SemiAbelianHomExtension.Edge.concl_unit_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:28:34.603659+00:00
-- url     : https://prove2.me/submissions/a19af710-1bdd-458b-9d80-9a02c6d50d19

import Mathlib
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_30.hex_ff.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_IsSemiAbelianUnit
import Theorems.hex_46.hex_a8.Thm_GlobalTheory_Published_SemiAbelianHomExtension_Edge_concl_of_exists
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
    (hS : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme S) (U : S.Opens) (hU : Dense (U : Set S)) (H : Over S)
    [GrpObj H] (hG : IsSemiAbelian (𝟙_ (Over S))) (hH : IsSemiAbelian H) : Concl U (𝟙_ (Over S)) H := by
  refine concl_of_exists hS U hU _ H hG hH fun f hf => ⟨η, ?_⟩
  have h := hf.one_hom
  rw [Functor.obj.η_def, Functor.obj.η_def, Category.assoc, cancel_epi, toUnit_unique η (𝟙 _),
    CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h.symm
end GlobalTheory.Published.SemiAbelianHomExtension.Edge
