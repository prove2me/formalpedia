-- Prove2me | solution 1 for GlobalTheory.T.linearlyDisjoint_functionField_of_flat_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:01:44.63252+00:00
-- url     : https://prove2.me/submissions/89c6459b-5859-449d-87cf-7fc3ba3a02b5

import Mathlib
import Definitions.hex_ba.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearlyDisjointFunctionFieldOfFlatBaseChange
import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_07.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearlyDisjointFunctionFieldOfFlatBaseChangeStatement
import Theorems.hex_f0.hex_fa.Thm_GlobalTheory_Desc_FlatLin_linDisj_of_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (T D : Type) [CommRing T] [CommRing D] (a : T →+* D), a.Flat → ∀ (H : Over (Sp T)) [IsIntegral H.left] (H' : Over (Sp D)) [IsIntegral H'.left] (π : H'.left ⟶ H.left) (θ : H.left.functionField →+* H'.left.functionField), IsPullback π H'.hom H.hom (spMap a) → PFF (𝟙 _) π θ → LinDisj (GlobalTheory.Desc.cst H.hom) (GlobalTheory.Desc.cst H'.hom) θ := by
  first | exact @GlobalTheory.Desc.FlatLin.linDisj_of_flat | exact GlobalTheory.Desc.FlatLin.linDisj_of_flat | (intros; apply GlobalTheory.Desc.FlatLin.linDisj_of_flat <;> assumption)
end _root_.GlobalTheory.T
