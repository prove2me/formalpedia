-- Prove2me | solution 1 for GlobalTheory.EndLoc.ActUnr.adj_along
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:07:57.147868+00:00
-- url     : https://prove2.me/submissions/86211dbc-637b-4d85-80b4-47547ffb617a

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_56.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfPullbackQuotientEq
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_91.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedAdjointRingActionScheme
import Theorems.hex_7c.hex_1f.Thm_GlobalTheory_EndLoc_ActUnr_lbIso_pullPull_along
import Theorems.hex_af.hex_98.Thm_GlobalTheory_EndLoc_ActUnr_sqMap_fst
import Theorems.hex_37.hex_7b.Thm_GlobalTheory_EndLoc_ActUnr_sqMap_snd
import Theorems.hex_d5.hex_2e.Thm_GlobalTheory_EndLoc_ActUnr_lift_left_comp_sqMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.EndLoc GlobalTheory.EndLoc.ActUnr
variable {O : Type} [Ring O]
namespace GlobalTheory.EndLoc.ActUnr
theorem _root_.solution {H T : Scheme.{0}} {AH : Over H} {AT : Over T} [GrpObj AH] [GrpObj AT] {g : T ⟶ H}
    {χ : AT.left ⟶ AH.left} (w : χ ≫ AH.hom = AT.hom ≫ g) (act : O → (AH ⟶ AH)) (v : O → (AT ⟶ AT))
    (hv : ∀ a, (v a).left ≫ χ = χ ≫ (act a).left) {X : Scheme.{0}} (Q : LB X) (φ₂ : (AH ⊗ AH).left ⟶ X)
    (bar : O → O) (h : Adj AH (Q.pull φ₂) bar act) : Adj AT (Q.pull (sqMap w ≫ φ₂)) bar v := fun a =>
  lbIso_pullPull_along Q φ₂ _ _ (sqMap w ≫ φ₂) _ _ (sqMap w) rfl
    (lift_left_comp_sqMap w _ _ _ _
      (by rw [Over.comp_left, Category.assoc, hv, ← Category.assoc, ← sqMap_fst w, Category.assoc, Over.comp_left])
      (by rw [sqMap_snd]))
    (lift_left_comp_sqMap w _ _ _ _ (by rw [sqMap_fst])
      (by rw [Over.comp_left, Category.assoc, hv, ← Category.assoc, ← sqMap_snd w, Category.assoc, Over.comp_left]))
    (h a)
end GlobalTheory.EndLoc.ActUnr
