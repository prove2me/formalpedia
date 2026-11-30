-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Same.exists_minor_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:41.785902+00:00
-- url     : https://prove2.me/submissions/007d1276-fc51-4a0d-87de-7b33e9a1a8b9

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_32.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTwoFramesComparison
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_3b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryTwistMinorOtherStepsStatement
import Definitions.hex_42.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryTwistMinorScalarStatement
import Definitions.hex_20.hex_89.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockTriangularOfProportionalMinorsStatement
import Definitions.hex_97.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentOrbitComparison
import Theorems.hex_e6.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_minor_one
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_48.hex_65.Thm_GlobalTheory_T_block_diagonal_minor_vanishing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Same
variable {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Same
theorem _root_.solution (hj : j ≤ N) (i : Fin N) {h : Matrix (Fin N) (Fin N) ℂ} (hd : h.det ≠ 0) :
    ∃ I, minorIJ h I (stepCols N j i) ≠ 0 := by
  by_contra hc
  push_neg at hc
  have e := (GlobalTheory.T.block_diagonal_minor_vanishing ℂ N j i hj).1 h⁻¹ h (stepCols N j i) (stepCols N j i)
  rw [Matrix.nonsing_inv_mul _ hd.isUnit, minor_one, Finset.sum_eq_zero fun I _ => by rw [hc I, mul_zero]] at e
  exact one_ne_zero e
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Same
