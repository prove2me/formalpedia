-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.det_sel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:04:57.880604+00:00
-- url     : https://prove2.me/submissions/9d5ec178-23f9-4d67-a117-01eeb7c57ec5

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_f9.hex_45.Def_ReciprocityTheory_SemistableReduction_SemiContractA
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix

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
theorem _root_.solution (S : Matrix (Fin 2) (Fin 2) ℂ) (r s : Fin 2) : ((selCol r)ᴴ * S * selCol s).det = S r s := by
  rw [det_fin_one]
  fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, selCol, Fin.sum_univ_two, conjTranspose_apply]
end GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
