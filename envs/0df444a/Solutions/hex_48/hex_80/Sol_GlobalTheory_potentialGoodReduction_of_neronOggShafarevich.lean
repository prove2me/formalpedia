-- Prove2me | solution 1 for GlobalTheory.potentialGoodReduction_of_neronOggShafarevich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:01:42.74567+00:00
-- url     : https://prove2.me/submissions/798c52aa-d9e7-4387-a4dd-41d0dae31174

import Mathlib
import Definitions.hex_0d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageInertiaOfPotentialGoodReductionStatement
import Definitions.hex_ce.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPotentialGoodReductionOfFiniteImageInertiaStatement
import Definitions.hex_6c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialGoodReductionOfNeronOggShafarevich
import Theorems.hex_72.hex_24.Thm_GlobalTheory_T_finite_image_inertia_of_potentialGoodReduction_alt
import Theorems.hex_e9.hex_da.Thm_GlobalTheory_T_hasPotentialGoodReduction_of_finite_image_inertia_alt
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    GlobalTheory.Published.NeronOggShafarevichSt → GlobalTheory.Published.PotentialGoodReductionSt := by
  intro h R K Ω _ _ _ _ _ _ _ _ _ _ V hV A _ _ hA l _ hl
  exact ⟨GlobalTheory.T.finite_image_inertia_of_potentialGoodReduction_alt h R K Ω V hV A hA l hl, GlobalTheory.T.hasPotentialGoodReduction_of_finite_image_inertia_alt h R K Ω V hV A hA l hl⟩
end GlobalTheory
