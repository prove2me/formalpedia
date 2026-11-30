-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.log_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:09:22.448304+00:00
-- url     : https://prove2.me/submissions/35ed6ad4-58fe-45a0-8a3f-258c6ff7bc09

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_f9.hex_45.Def_ReciprocityTheory_SemistableReduction_SemiContractA
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
import Theorems.hex_36.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_re_pos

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
theorem _root_.solution {p m : ℂ} (hp : 0 < p) (hq : 0 < star m * p * m) :
    (1 / 2) * Real.log p.re + Real.log ‖m‖ = (1 / 2) * Real.log (star m * p * m).re := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hq
  have e : star m * p * m = ((‖m‖ ^ 2 : ℝ) : ℂ) * p := by
    have e0 : star m * m = ((‖m‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Complex.conj_mul' m
    rw [← e0]
    ring
  have hn : ‖m‖ ≠ 0 := norm_ne_zero_iff.2 hm
  rw [e, Complex.re_ofReal_mul, Real.log_mul (pow_ne_zero 2 hn) (re_pos hp).ne', Real.log_pow]
  push_cast
  ring
end GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
