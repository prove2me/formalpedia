-- Prove2me | solution 1 for GlobalTheory.ThickIso.Rel.succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:59:46.699008+00:00
-- url     : https://prove2.me/submissions/41998266-46e7-42df-88b0-4cf0484409d3

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPull
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Theorems.hex_54.hex_3b.Thm_P2M_GlobalTheory_LevelCompat_thickMap_O__cc5aa398615b
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThickIso
open GlobalTheory.TorusCoord GlobalTheory.TorusCoordPull
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R}
variable (hD : IsPullDeg (RingHom.id R) D D')
variable {e : ℕ} {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  (g : GtCoord I D e G) (g' : GtCoord I D' e G')
variable {hD g g'}
variable (hD g g')
variable {hD g g'}
namespace GlobalTheory.ThickIso
namespace Rel
theorem _root_.solution {g₁ : GtCoord I D (e + 1) G} {g₁' : GtCoord I D' (e + 1) G'}
    (hq : thickMap R I e G ≫ g₁.pG.left = g.pG.left)
    (ht : ∀ χ, LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ (g₁.t χ) (thickMap R I e G)) (g.t χ))
    (hq' : thickMap R I e G' ≫ g₁'.pG.left = g'.pG.left)
    (ht' : ∀ χ, LB.Gen.Corr D'.P.L _ _ _ _ (LB.pullGen D'.P.L _ _ (g₁'.t χ) (thickMap R I e G')) (g'.t χ))
    {W : Scheme.{0}} {x' : W ⟶ (thickObj R I e G').left} {x : W ⟶ (thickObj R I e G).left}
    (h : Rel hD g g' x' x) : Rel hD g₁ g₁' (x' ≫ thickMap R I e G') (x ≫ thickMap R I e G) := by
  refine ⟨?_, fun χ w J J' hJ hJ' => ?_⟩
  · simp only [Category.assoc, reassoc_of% hq', hq]
    simpa only [Category.assoc] using h.1
  · have e1 : val (g₁.t (hD.xe χ)) (x ≫ thickMap R I e G) w J = val (g.t (hD.xe χ)) x w J :=
      (val_pull hJ _ _ _).symm.trans (val_corr hJ (ht _) x)
    have e2 : val (g₁'.t χ) (x' ≫ thickMap R I e G') w J' = val (g'.t χ) x' w J' :=
      (val_pull hJ' _ _ _).symm.trans (val_corr hJ' (ht' _) x')
    rw [e1, e2, h.2 χ w J J' hJ hJ']
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Category.assoc, GlobalTheory.LevelCompat.thickMap_Oφ g' g₁' hq' χ k]
end Rel
end GlobalTheory.ThickIso
