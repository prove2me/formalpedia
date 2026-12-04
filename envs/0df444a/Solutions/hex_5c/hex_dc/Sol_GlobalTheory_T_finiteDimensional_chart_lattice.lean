-- Prove2me | solution 1 for GlobalTheory.T.finiteDimensional_chart_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:50:36.376578+00:00
-- url     : https://prove2.me/submissions/4faf11fb-d2bb-498e-a641-2ed4ec98c9c4

import Mathlib
import Definitions.hex_d6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalChartLattice
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionBound
import Definitions.hex_ea.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaOne
import Definitions.hex_6b.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_Imports
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalChartLatticeStatement
import Theorems.hex_f7.hex_81.Thm_GlobalTheory_CompanionTheory_GenericFibre_finiteDimensional_chartLatQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω) (D : ℕ) (b : K → ℤ), IsArithVar (mCoordIdeal y) (D + 1) → FiniteDimensional ℚ (chartLatQ y b 1) := by
  first | exact @GlobalTheory.CompanionTheory.GenericFibre.finiteDimensional_chartLatQ | exact GlobalTheory.CompanionTheory.GenericFibre.finiteDimensional_chartLatQ | (intros; apply GlobalTheory.CompanionTheory.GenericFibre.finiteDimensional_chartLatQ <;> assumption)
end _root_.GlobalTheory.T
