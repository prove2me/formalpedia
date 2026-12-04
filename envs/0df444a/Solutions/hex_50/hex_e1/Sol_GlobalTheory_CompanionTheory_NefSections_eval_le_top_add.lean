-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NefSections.eval_le_top_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:24:30.624151+00:00
-- url     : https://prove2.me/submissions/3a9590ca-ef1e-4f80-9ff5-34b0186f23b0

import Mathlib
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionBound
import Definitions.hex_ea.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaOne
import Definitions.hex_6b.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_Imports
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_d6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalChartLattice
import Definitions.hex_c8.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankChartLatQMono
import Definitions.hex_e6.hex_5c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KleimanInputUniverseZero
import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KTwins
import Definitions.hex_7d.hex_65.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_A36
import Definitions.hex_95.hex_bc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuaNum
import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiubOf
import Definitions.hex_41.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfIsSubvar
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
import Definitions.hex_ac.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefPlusAmpleDegree
import Definitions.hex_69.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsLinearIndependentOfGenerates
import Definitions.hex_87.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PCutRegular
import Definitions.hex_4e.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeDimensionUpper

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NefSections
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
namespace GlobalTheory.CompanionTheory.NefSections
theorem _root_.solution (P : Polynomial ℚ) (e : ℕ) (hP : P.natDegree ≤ e + 1) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ((P.eval (n : ℚ) : ℚ) : ℝ) ≤ ((P.coeff (e + 1) : ℚ) : ℝ) * (n : ℝ) ^ (e + 1) + C * (n : ℝ) ^ e := by
  refine ⟨∑ i ∈ Finset.range (e + 1), |((P.coeff i : ℚ) : ℝ)|, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_range_succ]
  push_cast
  rw [add_comm, Finset.sum_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  calc ((P.coeff i : ℚ) : ℝ) * (n : ℝ) ^ i ≤ |((P.coeff i : ℚ) : ℝ)| * (n : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |((P.coeff i : ℚ) : ℝ)| * (n : ℝ) ^ e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 hi') (abs_nonneg _)
end GlobalTheory.CompanionTheory.NefSections
