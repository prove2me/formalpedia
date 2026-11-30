-- Prove2me | solution 1 for GlobalTheory.T.rational_weight_integral_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:28:01.95601+00:00
-- url     : https://prove2.me/submissions/ca3c7eae-3d48-44a8-b768-8c1cfd3a07db

import Mathlib
import Definitions.hex_0c.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RationalWeightIntegralCoeffs
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_f5.hex_24.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RationalWeightIntegralCoeffsStatement
import Theorems.hex_d1.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Top_clear_rat_weight_coef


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
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] (N : ℕ) (M : RootModel Ψ N) (lam : Wt Ψ N) (s : ℚ), IsRatWt lam → ∃ (q : ℕ) (n : Option (Ψ × Fin N) → ℤ), 0 < q ∧ ∀ j, (n j : ℝ) = q * M.coef lam s j := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.clear_rat_weight_coef | exact GlobalTheory.CompanionTheory.Ar.Top.clear_rat_weight_coef | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.clear_rat_weight_coef <;> assumption)
end _root_.GlobalTheory.T
