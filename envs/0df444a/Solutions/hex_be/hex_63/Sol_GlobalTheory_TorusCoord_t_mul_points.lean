-- Prove2me | solution 1 for GlobalTheory.TorusCoord.t_mul_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:07:54.876259+00:00
-- url     : https://prove2.me/submissions/b8eb9e93-cbb6-460c-ad87-877d45795ed3

import Mathlib
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_b3.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ESecStruct
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Theorems.hex_90.hex_62.Thm_GlobalTheory_TorusCoord_val_lhs
import Theorems.hex_ef.hex_18.Thm_GlobalTheory_TorusCoord_val_rhs
import Theorems.hex_ba.hex_cf.Thm_GlobalTheory_TorusCoord_val_t_mul_points
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusCoord
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G)
namespace GlobalTheory.TorusCoord
theorem _root_.solution (hGF : GlobalFnsSt) {T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))}
    (x x' : T ⟶ thickObj R I e G) (χ : D.X) :
    LB.Gen.Corr D.P.L _ _ _ _
      (LB.mulGen D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ (g.t χ) (x * x').left)
        (DegPre.cubAtT D ((Over.map (thick R I e)).obj T)
          (DegPre.cT D ((Over.map (thick R I e)).obj T) χ)
          ((Over.map (thick R I e)).map x ≫ g.pG) ((Over.map (thick R I e)).map x' ≫ g.pG)))
      (LB.mulGen D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ (g.t χ) x.left)
        (LB.pullGen D.P.L _ _ (g.t χ) x'.left)) := by
  refine corr_of_val D.P.isLB fun y J hJ => ?_
  refine (val_lhs g χ hJ x x' (𝟙 T)).trans (Eq.trans ?_ (val_rhs g χ hJ x x' (𝟙 T)).symm)
  exact val_t_mul_points g hGF χ _ _ y J hJ
end GlobalTheory.TorusCoord
