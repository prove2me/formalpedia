-- Prove2me | solution 1 for GlobalTheory.PullbackValuation.gs_gF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:57:00.224038+00:00
-- url     : https://prove2.me/submissions/445d0d5a-f484-46d0-9d3b-44d999048633

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfEq
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralBasis
import Theorems.hex_58.hex_7e.Thm_GlobalTheory_IntegralCoord_gs_appTop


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PullbackValuation
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
omit [IsDiscreteValuationRing V]
namespace GlobalTheory.PullbackValuation
theorem _root_.solution (D : DegPre V) (F : Type) [Field F] [Algebra (FractionRing V) F] {Z : Scheme.{0}}
    (r : Z ⟶ (DegPre.BF D F).left) (z : Z) (x : F) :
    gs r z ⊤ (gF D F x) = cst (r ≫ (fst (TF (R := V) F) D.P.A).left) z x :=
  GlobalTheory.IntegralCoord.gs_appTop r (fst (TF (R := V) F) D.P.A).left z _
end GlobalTheory.PullbackValuation
