-- Prove2me | solution 2 for GlobalTheory.weilIs_iso_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:52:32.641191+00:00
-- url     : https://prove2.me/submissions/8ed0eb93-98d9-4189-ac00-3f5aaded0c1c

import Mathlib
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Theorems.hex_99.hex_3f.Thm_GlobalTheory_weilIs_grpPullback_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
open WeilCube
namespace GlobalTheory
theorem _root_.solution (hG : GlobalFnsSt) (hC : CubeSt) {S : Scheme.{0}} [IsLocallyNoetherian S] (P' P : PolAV S)
    (θ : P'.A ≅ P.A) [IsMonHom θ.hom] (w : LB.Iso P'.L (P.L.pull θ.hom.left)) (hw : w.IsGen) {T : Over S} (k : ℕ)
    (x y : T ⟶ P'.A) (hx : x ^ k = 1) (hy : y ^ k = 1) (e : Γ(T.left, ⊤)ˣ) :
    WeilIs P.A P.L k (x ≫ θ.hom) (y ≫ θ.hom) e ↔ WeilIs P'.A P'.L k x y e :=
  weilIs_grpPullback_iff hG hC P P' (isGrpPullback_of_iso θ) w hw (t := T.hom) (t' := T.hom) (Category.comp_id _).symm
    k x y hx hy (x ≫ θ.hom) (y ≫ θ.hom) rfl rfl e
end GlobalTheory
