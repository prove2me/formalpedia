-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced.PowTauBalanced.act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:59:07.399107+00:00
-- url     : https://prove2.me/submissions/1c12e76a-5800-47ee-a20f-ba67bc2a8f82

import Mathlib
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_DiagonalPowerBalanced
import Theorems.hex_4e.hex_18.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DiagonalPowerBalanced_diagOnB_iff
import Theorems.hex_68.hex_0c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DiagonalPowerBalanced_diagOnX_iff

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
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out
namespace GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced
namespace PowTauBalanced
theorem _root_.solution (h : PowTauBalanced) : PowTauBalancedAct := by
  intro R _ _ I D D' n p O _ _ _ act a
  exact h R D.toPre D'.toPre n p _ _ _ _ _ _ _ _
    ((diagOnB_iff p _ _).2 rfl) ((diagOnB_iff p _ _).2 rfl)
    ((diagOnX_iff p _ _).2 rfl) ((diagOnX_iff p _ _).2 rfl)
    (act.c_lin a) (act.c_lin (star a)) (act.tau_bal a)
end PowTauBalanced
end GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced
