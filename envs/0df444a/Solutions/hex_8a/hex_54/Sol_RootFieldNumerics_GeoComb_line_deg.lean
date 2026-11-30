-- Prove2me | solution 1 for RootFieldNumerics.GeoComb.line_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:32:58.925301+00:00
-- url     : https://prove2.me/submissions/c2d9393e-896d-4f41-8bc2-48d76f3b79d4

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_0b.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralMultilinearStatement
import Definitions.hex_d0.hex_63.Def_Development_WeilBound_CoreStatements_FlagImmersions_RootModelPointsIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open RootFieldNumerics RootFieldNumerics.GeoComb
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
namespace RootFieldNumerics.GeoComb
theorem _root_.solution (M : RootModel Ψ N) (t t' : ℝ) (j : Option (Ψ × Fin N)) : (M.line t j).a = (M.line t' j).a := by
  cases j with
  | none => rfl
  | some r => simp [RootModel.line, M.x_deg]
end RootFieldNumerics.GeoComb
