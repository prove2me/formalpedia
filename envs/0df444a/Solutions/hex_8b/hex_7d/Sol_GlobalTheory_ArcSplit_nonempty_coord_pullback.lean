-- Prove2me | solution 1 for GlobalTheory.ArcSplit.nonempty_coord_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:04:32.635139+00:00
-- url     : https://prove2.me/submissions/a53e4af7-ad09-4d7a-887e-b094bc55f64a

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_70.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIsSemiAbelianIsGt
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAbelianSchemeThick
import Definitions.hex_1c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyGtCoordOfIsGt
import Definitions.hex_d2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitOverOfHasArcData
import Theorems.hex_44.hex_39.Thm_P2M_GlobalTheory_ArcSplit_O__push_ff8b978e4928
import Theorems.hex_24.hex_c0.Thm_GlobalTheory_GtBaseChange_isGt_extBC
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6e.hex_d4.Thm_GlobalTheory_nonempty_gtCoord_of_isGt
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_79.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGt_of_iso
import Theorems.hex_01.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_linComb
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ArcSplit
open CoordToExt TorusCoord
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R)
variable {D} {R' : Type} [CommRing R'] [IsDomain R'] {D' : DegPre R'}
  {f : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)} {φ : D'.P.A.left ⟶ D.P.A.left}
namespace GlobalTheory.ArcSplit
theorem _root_.solution (hG : GlobalFnsSt) (h : IsGrpPullback D'.P.A D.P.A f φ)
    (w : LB.Iso D'.P.L (D.P.L.pull φ)) (hw : w.IsGen) (xe : D'.X ≃+ D.X)
    (hc : ∀ y, (D'.c y).left ≫ φ = f ≫ (D.c (xe y)).left) (I : Ideal R') (e : ℕ)
    (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (hE : (extOf D).IsGt G) :
    Nonempty (GtCoord I D' e ((Over.pullback f).obj G)) := by
  obtain ⟨d⟩ := hE
  obtain ⟨β, hβ, hβ'⟩ := grpPullback_iso (isGrpPullback_pullback D.P.A (thick R' I e ≫ f))
    ((isGrpPullback_pullback D'.P.A (thick R' I e)).comp h)
  obtain ⟨κ, hκ, -⟩ := grpPullback_iso (isGrpPullback_pullback G (thick R' I e ≫ f))
    ((isGrpPullback_pullback ((Over.pullback f).obj G) (thick R' I e)).comp (isGrpPullback_pullback G f))
  refine nonempty_gtCoord_of_isGt hG R' I D' e _ (GtBaseChange.extBC (thick R' I e ≫ f) (extOf D)) β xe hβ
    (fun χ => ?_) (isGt_of_iso κ (GtBaseChange.isGt_extBC _ _ G d))
  refine LBIso.chartPull (chartPullOut D.P.L (D.Oφ (𝟙 _) (xe χ)) Oε _ _ fun k => ?_) (chartPullId _)
    (iso_linComb ((isGen_iff w).1 hw) _ Oε).symm
  rw [Category.assoc, Oφ_push h (hc χ) k, ← Category.assoc]
  exact congrArg (· ≫ _) ((Category.assoc _ _ _).trans hβ')
end GlobalTheory.ArcSplit
