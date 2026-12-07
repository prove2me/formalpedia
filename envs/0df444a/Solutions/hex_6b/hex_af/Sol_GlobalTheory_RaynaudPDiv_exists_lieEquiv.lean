-- Prove2me | solution 1 for GlobalTheory.RaynaudPDiv.exists_lieEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:18.880271+00:00
-- url     : https://prove2.me/submissions/7f47ff89-43ba-46a9-8a74-ef2360320507

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
import Definitions.hex_82.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueTangent
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_90.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionPointsDivisible
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPoint
import Theorems.hex_ec.hex_0b.Thm_GlobalTheory_AbelianPDiv_one_left
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_4c.hex_ce.Thm_GlobalTheory_GeomPointSections_PullRel_unique_left
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_41.hex_90.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_unique_left
import Theorems.hex_80.hex_9b.Thm_GlobalTheory_PDivGroup_TorsionTower_existsUnique_lieCorr
import Theorems.hex_04.hex_d8.Thm_GlobalTheory_PDivGroup_TorsionTower_existsUnique_tangent
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_5a.hex_72.Thm_GlobalTheory_VB_IsMaxSubDeg_unique
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_WeierstrassCurve_IsAddLawHom_unique
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.KernelNoTorsion
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RaynaudPDiv
namespace GlobalTheory.RaynaudPDiv
theorem _root_.solution (p : ℕ) (O : Type) [CommRing O] [IsAdicComplete (Ideal.span {(p : O)}) O]
    (A : Over (Sp O)) [GrpObj A] [Smooth A.hom] (G : PDivGroup p O) (t : G.TorsionTower A) :
    ∃ l : LieG A ≃ G.Lie, ∀ x, t.LieCorr (l x) x.1 := by
  have ht : ∀ v : epsR O ⟶ A, ptMap (TrivSqZeroExt.fstHom O O O) ≫ v = toUnit (specO O O) ≫ η[A] ↔
      IsTangent v := fun v => by
    have e : (toUnit (specO O O) ≫ η[A]).left = η[A].left :=
      (AbelianPDiv.one_left O).trans ((congrArg (· ≫ η[A].left) (Cris.spMap_id O)).trans (Category.id_comp _))
    exact ⟨fun h => (congrArg Over.Hom.left h).trans e, fun h => Over.OverMorphism.ext (h.trans e.symm)⟩
  choose f hf using fun x : LieG A => (t.existsUnique_lieCorr ((ht _).1 x.2)).exists
  refine ⟨.ofBijective f ⟨fun x x' e => Subtype.ext ?_, fun y => ?_⟩, hf⟩
  · exact (TorsionTower.existsUnique_tangent p O G A t (f x)).unique (hf x) (e ▸ hf x')
  · obtain ⟨v, hv⟩ := (TorsionTower.existsUnique_tangent p O G A t y).exists
    exact ⟨⟨v, (ht v).2 hv.1⟩, (hf _).unique_left hv⟩
end GlobalTheory.RaynaudPDiv
