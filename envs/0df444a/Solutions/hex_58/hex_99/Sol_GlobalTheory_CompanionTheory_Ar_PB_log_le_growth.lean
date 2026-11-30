-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.log_le_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:28:56.008805+00:00
-- url     : https://prove2.me/submissions/55f2dad8-8fa4-486e-b2b0-215c5a7b49ff

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_3e.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularPotentialLogGrowthPsh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution {r Q D l : ℝ} (hr : 0 < r) (h : r ≤ Q + D * l) (hl : 0 ≤ l) :
    Real.log r ≤ (|Real.log (|Q| + |D| + 1)| + 1) * Real.log (Real.exp 1 + l) := by
  set K : ℝ := |Q| + |D| + 1 with hK
  have hK1 : 1 ≤ K := by have := abs_nonneg Q; have := abs_nonneg D; linarith
  have hK0 : 0 < K := by linarith
  have he1 : 1 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hpos : 0 < Real.exp 1 + l := by linarith
  have hle : r ≤ K * (Real.exp 1 + l) := by
    have h1 : Q ≤ K := by have := le_abs_self Q; have := abs_nonneg D; linarith
    have h2 : D ≤ K := by have := le_abs_self D; have := abs_nonneg Q; linarith
    have h3 : K ≤ K * Real.exp 1 := le_mul_of_one_le_right hK0.le he1
    have h4 : D * l ≤ K * l := mul_le_mul_of_nonneg_right h2 hl
    nlinarith
  have hlog := Real.log_le_log hr hle
  rw [Real.log_mul hK0.ne' hpos.ne'] at hlog
  have hL : 1 ≤ Real.log (Real.exp 1 + l) := by
    have := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hl (a := Real.exp 1))
    rwa [Real.log_exp] at this
  have h5 : Real.log K ≤ |Real.log K| * Real.log (Real.exp 1 + l) :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hL)
  nlinarith
end GlobalTheory.CompanionTheory.Ar.PB
