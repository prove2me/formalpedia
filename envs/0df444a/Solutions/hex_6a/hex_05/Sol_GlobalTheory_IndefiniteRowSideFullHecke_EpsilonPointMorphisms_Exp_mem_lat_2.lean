-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPointMorphisms.Exp.mem_lat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:00:54.10421+00:00
-- url     : https://prove2.me/submissions/8bd0932d-86c4-4457-a22c-b0940bd38456

import Mathlib
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_ee.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ExponentialDifferential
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Real
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPointMorphisms
open GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPointMorphisms.Exp
variable {A : Over (Sp ℂ)} [GrpObj A] {g : ℕ} (E : Exp A g)
theorem solution (z : Fin g → ℂ) : z ∈ E.lat ↔ E.exp z = 1 := by 
  exact Iff.rfl
