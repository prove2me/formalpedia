-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.degFl_muR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:52:14.560023+00:00
-- url     : https://prove2.me/submissions/9fa9c3d4-098e-4433-93e6-4b24a6ada93d

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_b4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPowerSumOneZeroStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_ea.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBound
import Theorems.hex_f5.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_degFl_eq_flR
import Theorems.hex_aa.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_flagInt_eq
import Theorems.hex_10.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_dimN_eq
import Theorems.hex_59.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_negX_pow_mul
import Theorems.hex_fd.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_map_J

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
    degFl ((muR j : RP Ψ N) ^ dimX Ψ N j * fibClass j) = ((Jint Ψ N j ((-1) ^ dimX Ψ N j) : ℚ) : ℝ) := by
  rw [degFl_eq_flR, negX_pow_mul, Jint, flagInt_eq, map_J, dimN_eq]
  push_cast
  rfl
end GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
