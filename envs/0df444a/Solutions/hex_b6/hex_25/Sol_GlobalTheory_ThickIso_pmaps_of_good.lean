-- Prove2me | solution 1 for GlobalTheory.ThickIso.pmaps_of_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:58:32.582492+00:00
-- url     : https://prove2.me/submissions/2fcd50fe-2316-479b-b4b3-9789154d22ee

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPull
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Theorems.hex_63.hex_b9.Thm_GlobalTheory_TorusCoordPull_exists_pmaps
import Theorems.hex_78.hex_08.Thm_GlobalTheory_TorusCoordPull_val_of_pmaps
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_bd.hex_52.Thm_P2M_GlobalTheory_TorusCoordPull_exists_good__38f148e1dff0
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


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
namespace GlobalTheory.ThickIso
theorem _root_.solution {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
    {w : LB.Iso L' (L.pull F)} (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB) {φ' : K → (Y' ⟶ X')}
    {φ : K → (Y ⟶ X)} {ε : K → ℤ} {h : Y' ⟶ Y} (hψ : ∀ k, φ' k ≫ F = h ≫ φ k)
    {a : LB.Gen (LB.LinComb L' φ' ε)} (ha : a.IsGen) {t : LB.Gen (LB.LinComb L φ ε)} (ht : t.IsGen)
    (H : ∀ (y : Y') J J', Good L y J → Good L' y J' →
      val t (𝟙 _ ≫ h) y J = (∏ k, om w y J J' (𝟙 _ ≫ φ' k) ^ ε k) * val a (𝟙 _) y J') :
    PMaps w φ' φ ε a t h := by
  obtain ⟨a0, ha0, H0⟩ := exists_pmaps hw hL hL' hψ t ht
  have hs : ∀ q, a.s q = a0.s q := by
    intro q
    apply unit_ext
    intro x hx
    obtain ⟨J', hJ'⟩ := TorusCoordPull.exists_good' hL' x
    obtain ⟨J, hJ⟩ := TorusCoordPull.exists_good' hL x
    have hv : val a (𝟙 _) x J' = val a0 (𝟙 _) x J' :=
      mul_left_cancel ((H x J J' hJ hJ').symm.trans (val_of_pmaps hψ H0 (𝟙 _) hJ hJ'))
    have hm := Good.mem hJ' φ' (𝟙 _)
    show gm (𝟙 Y') x (LB.wchart L' φ' q) (a.s q) = gm (𝟙 Y') x (LB.wchart L' φ' q) (a0.s q)
    rw [gen_trans ha (𝟙 _) x hx hm, gen_trans ha0 (𝟙 _) x hx hm]
    congr 1
  intro Z r z p q hp hq
  rw [hs q]
  exact H0 Z r z p q hp hq
end GlobalTheory.ThickIso
