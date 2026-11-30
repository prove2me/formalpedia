-- Prove2me | solution 1 for GlobalTheory.ThickIso.exists_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:40:56.016053+00:00
-- url     : https://prove2.me/submissions/602e3460-3f70-43fa-9415-04e11289422e

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPull
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Theorems.hex_4c.hex_63.Thm_GlobalTheory_ThickIso_Rel_unique_right
import Theorems.hex_82.hex_ef.Thm_GlobalTheory_ThickIso_Rel_unique_left
import Theorems.hex_6e.hex_fa.Thm_GlobalTheory_ThickIso_Rel_comp_hom
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ThickIso_Rel_mul
import Theorems.hex_b2.hex_60.Thm_GlobalTheory_ThickIso_exists_fwd
import Theorems.hex_27.hex_93.Thm_GlobalTheory_ThickIso_exists_bwd
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_bf.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isMonHom_of_mul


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
namespace GlobalTheory.ThickIso
theorem _root_.solution (hG : GlobalFnsSt) : ∃ j : thickObj R I e G' ≅ thickObj R I e G, IsMonHom j.hom ∧
    ∀ (W : Scheme.{0}) (r : W ⟶ (thickObj R I e G').left), Rel hD g g' r (r ≫ j.hom.left) := by
  obtain ⟨j, hj⟩ := exists_fwd hD g g' hG
  obtain ⟨k, hk⟩ := exists_bwd hD g g' hG
  have hjk : j ≫ k = 𝟙 _ := by
    have := Rel.unique_left (hk _ (𝟙 _ ≫ j)) (hj _ (𝟙 _))
    simpa using this
  have hkj : k ≫ j = 𝟙 _ := by
    have := Rel.unique_right (hk _ (𝟙 _)) (hj _ (𝟙 _ ≫ k))
    simpa using this.symm
  have hjo : j ≫ (thickObj R I e G).hom = (thickObj R I e G').hom := by
    simpa using (hj _ (𝟙 _)).comp_hom
  have hko : k ≫ (thickObj R I e G').hom = (thickObj R I e G).hom := by
    have := (hk _ (𝟙 _)).comp_hom
    simp only [Category.id_comp] at this
    exact this.symm
  let J : thickObj R I e G' ⟶ thickObj R I e G := Over.homMk j hjo
  let K : thickObj R I e G ⟶ thickObj R I e G' := Over.homMk k hko
  refine ⟨⟨J, K, by ext; exact hjk, by ext; exact hkj⟩, ?_, fun W r => hj W r⟩
  refine isMonHom_of_mul J fun T x y => ?_
  ext
  exact Rel.unique_right (hj _ (x * y).left) (Rel.mul hG (hj _ x.left) (hj _ y.left))
end GlobalTheory.ThickIso
