-- Prove2me | solution 1 for GlobalTheory.T.root_model_curve_degree_nef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:50:37.140326+00:00
-- url     : https://prove2.me/submissions/09c88c00-9089-49af-9e78-e736cfcbcc79

import Mathlib
import Definitions.hex_56.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelCurveDegreeNef
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelCurveDegreeNefStatement
import Theorems.hex_3d.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Top_nefFib_integral_multiple


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] (N : ℕ) (M : RootModel Ψ N) (t : ℝ) (lam : Wt Ψ N) (s : ℝ) (q : ℕ) (n : Option (Ψ × Fin N) → ℤ), (∀ j, (n j : ℝ) = q * M.coef lam s j) → (∀ W : Ideal (MRing M.ι), (geoNum 1 W (fun _ => (combLine (M.line t) n).a) : ℝ) = q * M.curveDeg lam s W) ∧ (M.NefFib lam s → NefOnFibres M.P (combLine (M.line t) n).a) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.nefFib_integral_multiple | exact GlobalTheory.CompanionTheory.Ar.Top.nefFib_integral_multiple | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.nefFib_integral_multiple <;> assumption)
end _root_.GlobalTheory.T
