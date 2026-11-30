-- Prove2me | solution 1 for GlobalTheory.EndLoc.ActUnr.lbIso_pullPull_along
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:39:26.060687+00:00
-- url     : https://prove2.me/submissions/8b0d0ec7-b964-4448-9c26-3e716491c128

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_56.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfPullbackQuotientEq
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_91.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedAdjointRingActionScheme
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull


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
variable {X Y₁ Y₂ Z W : Scheme.{0}}
namespace GlobalTheory.EndLoc.ActUnr
theorem _root_.solution (Q : LB X) (φ₂ : Y₁ ⟶ X) (m₁ m₂ : Y₁ ⟶ Y₁) (φ₂' : Y₂ ⟶ X) (m₁' m₂' : Y₂ ⟶ Y₂)
    (u : Y₂ ⟶ Y₁) (hφ : φ₂' = u ≫ φ₂) (h₁ : m₁' ≫ u = u ≫ m₁) (h₂ : m₂' ≫ u = u ≫ m₂)
    (H : LBIso ((Q.pull φ₂).pull m₁) ((Q.pull φ₂).pull m₂)) :
    LBIso ((Q.pull φ₂').pull m₁') ((Q.pull φ₂').pull m₂') :=
  LBIso.chartPull
    (chartPullPullAlong Q φ₂' m₁' φ₂ m₁ u (by rw [hφ, ← Category.assoc, h₁, Category.assoc]))
    (chartPullPullAlong Q φ₂' m₂' φ₂ m₂ u (by rw [hφ, ← Category.assoc, h₂, Category.assoc])) H
end GlobalTheory.EndLoc.ActUnr
