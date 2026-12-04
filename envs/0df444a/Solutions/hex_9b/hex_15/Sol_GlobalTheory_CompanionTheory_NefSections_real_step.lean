-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NefSections.real_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:24:35.836438+00:00
-- url     : https://prove2.me/submissions/73925b68-3d0d-4d52-932f-68717735e68d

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
theorem _root_.solution {X G ε' ε C A nR T fc : ℝ} (d : ℕ) (hfc : 0 < fc) (hG : 0 ≤ G) (hε' : 0 < ε') (hε : 2 * ε' ≤ ε)
    (hA : 1 ≤ A) (hn : 0 ≤ nR) (hAT : A * nR ≤ T) (hX : X ≤ A ^ (d + 1) * (G + ε'))
    (hT : |C| * fc ≤ ε' * T) (h1T : 1 ≤ T) {v : ℝ} (hv : v ≤ X * nR ^ (d + 1) / fc + C * nR ^ d) :
    v ≤ (G + ε) * T ^ (d + 1) / fc := by
  have hT0 : 0 ≤ T := by linarith
  have hnT : nR ≤ T := by nlinarith
  have h1 : X * nR ^ (d + 1) / fc ≤ (G + ε') * T ^ (d + 1) / fc := by
    apply div_le_div_of_nonneg_right _ hfc.le
    calc X * nR ^ (d + 1) ≤ (A ^ (d + 1) * (G + ε')) * nR ^ (d + 1) :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = (G + ε') * (A * nR) ^ (d + 1) := by rw [mul_pow]; ring
      _ ≤ (G + ε') * T ^ (d + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hAT _) (by linarith)
  have h2 : C * nR ^ d ≤ ε' * T ^ (d + 1) / fc := by
    rw [le_div_iff₀ hfc]
    calc C * nR ^ d * fc ≤ |C| * T ^ d * fc := by
          apply mul_le_mul_of_nonneg_right _ hfc.le
          calc C * nR ^ d ≤ |C| * nR ^ d := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
            _ ≤ |C| * T ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hnT _) (abs_nonneg _)
      _ = (|C| * fc) * T ^ d := by ring
      _ ≤ (ε' * T) * T ^ d := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = ε' * T ^ (d + 1) := by ring
  have h3 : (G + ε') * T ^ (d + 1) / fc + ε' * T ^ (d + 1) / fc ≤ (G + ε) * T ^ (d + 1) / fc := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hfc.le
    have : 0 ≤ T ^ (d + 1) := by positivity
    nlinarith
  linarith
end GlobalTheory.CompanionTheory.NefSections
