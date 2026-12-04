-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.testDeg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:08:25.07379+00:00
-- url     : https://prove2.me/submissions/008ed6eb-2127-404e-8da3-77fb43766f71

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_b4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPowerSumOneZeroStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_ea.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBound
import Theorems.hex_25.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_muSmall_of_le
import Theorems.hex_bd.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_muR_sub_muSmall
import Theorems.hex_9b.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_degFl_sAll_mul
import Theorems.hex_a2.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_degFl_muR
import Theorems.hex_8b.hex_20.Thm_Formalism_DegreeFormula_PPowSum_degFl_add
import Theorems.hex_37.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Top_Model_degFl_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
open GroundTheory.Heights₂.Heights.LowerBoundFree (FA Jint fib dimN)
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
theorem _root_.solution (j : ℕ) :
    testDeg Ψ N j = ((Jint Ψ N j ((-1) ^ dimX Ψ N j) : ℚ) : ℝ) := by
  rw [← degFl_muR, testDeg]
  by_cases h : N - j ≤ j
  · rw [muSmall_of_le h]
  · have e := geom_sum₂_mul (muR j : RP Ψ N) (muSmall j) (dimX Ψ N j)
    rw [muR_sub_muSmall h] at e
    have e2 : (muR j : RP Ψ N) ^ dimX Ψ N j * fibClass j = muSmall j ^ dimX Ψ N j * fibClass j +
        sAll * ((∑ i ∈ Finset.range (dimX Ψ N j), (muR j : RP Ψ N) ^ i * muSmall j ^ (dimX Ψ N j - 1 - i)) *
          fibClass j) := by
      rw [← mul_assoc, mul_comm sAll, e]
      ring
    rw [e2, Model.degFl_add, degFl_sAll_mul, add_zero]
end GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
