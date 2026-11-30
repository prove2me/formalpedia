-- Prove2me | solution 1 for GlobalTheory.FormalPoint.appTop_eq_one_of_gm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:26:45.660971+00:00
-- url     : https://prove2.me/submissions/b4999efd-c94a-4b9f-88c1-31cedf2f51b1

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_b2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPushoutQuotientMap
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Theorems.hex_cb.hex_f0.Thm_GlobalTheory_FormalPoint_appTop_eq_of_gm
import Theorems.hex_8a.hex_89.Thm_GlobalTheory_TorusCoord_appTop_eq_of_gm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {X Y : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
  {φ : K → (Y ⟶ X)} {ε : K → ℤ} {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ}
namespace GlobalTheory.FormalPoint
theorem _root_.solution {Z : Scheme.{0}} (r : Z ⟶ Y) (a : Γ(Y, ⊤)ˣ)
    (h : ∀ z, gm r z ⊤ a = 1) : r.appTop.hom a.val = 1 :=
  (appTop_eq_of_gm r r a 1 fun z => (h z).trans (map_one _).symm).trans (map_one _)
end GlobalTheory.FormalPoint
