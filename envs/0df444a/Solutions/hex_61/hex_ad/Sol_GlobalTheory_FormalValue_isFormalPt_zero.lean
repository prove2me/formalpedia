-- Prove2me | solution 1 for GlobalTheory.FormalValue.isFormalPt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:07:03.125039+00:00
-- url     : https://prove2.me/submissions/150984fb-2788-41c3-b701-afc63b2650e5

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Theorems.hex_36.hex_be.Thm_GlobalTheory_UnitValue_eSec_fGl
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_UnitValue_eSec_pGl
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalValue
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {S : Type} [CommRing S] {s : Sp S ⟶ Sp R}
variable {U} {g : GtPt D.toPre (Over.mk s)} {x : Sp S ⟶ G.left}
variable (U)
namespace GlobalTheory.FormalValue
theorem _root_.solution (φ : R →+* S) {g : GtPt D.toPre (Over.mk (spMap φ))} (hg : g.IsZero) :
    IsFormalPt U (I.map φ) g (spMap φ ≫ eSec G) := by
  intro e
  let r : Sp (S ⧸ I.map φ ^ (e + 1)) ⟶ Sp (R ⧸ I ^ (e + 1)) :=
    spMap (Ideal.quotientMap (I.map φ ^ (e + 1)) φ (by rw [← Ideal.map_pow]; exact Ideal.le_comap_map))
  have hr : r ≫ thick R I e = thick S (I.map φ) e ≫ spMap φ := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hb : basePt g = spMap φ ≫ eSec D.toPre.P.A := by
    refine (congrArg Over.Hom.left hg.1).trans ?_
    exact congrArg (· ≫ eSec D.toPre.P.A) ((Category.comp_id _).symm.trans (Over.w (toUnit (Over.mk (spMap φ)))))
  refine ⟨r ≫ eSec (thickObj R I e G), ?_, ?_, fun χ => corr_of_val D.toPre.P.isLB fun y J hJ => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (UnitValue.eSec_fGl (G := G) e)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eSec G) hr).trans (Category.assoc _ _ _))))
  · rw [hb]
    exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (UnitValue.eSec_pGl U e)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eSec D.toPre.P.A) hr).trans (Category.assoc _ _ _))))
  · refine (val_pull hJ _ _ _).trans (Eq.trans ?_ (val_pull hJ _ _ _).symm)
    rw [Category.id_comp, Category.id_comp]
    refine (val_pull hJ _ _ _).symm.trans ((val_corr hJ ((U.gt e).t_unit χ) r).trans ((val_one _).trans ?_))
    exact ((val_corr hJ (hg.2 χ) _).trans (val_one _)).symm
end GlobalTheory.FormalValue
