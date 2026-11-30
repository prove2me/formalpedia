-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SchurCalc.minor_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:11:55.882684+00:00
-- url     : https://prove2.me/submissions/a3668448-09c1-420a-a5cd-3cf9d28b01af

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_f9.hex_45.Def_ReciprocityTheory_SemistableReduction_SemiContractA
import Definitions.hex_c2.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJEqSubmatrix
import Theorems.hex_9f.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_PB_SchurCalc_minor_conjTranspose
import Theorems.hex_e4.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_mul_of_support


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
theorem _root_.solution {G h : Matrix (Fin N) (Fin N) ℂ} {I : Finset (Fin N)} (hG : ∀ k c, c ∈ I → k ∉ I → G k c = 0)
    (hh : ∀ k c, c ∈ I → k ∉ I → h k c = 0) :
    minorIJ (hᴴ * G * h) I I = star (minorIJ h I I) * minorIJ G I I * minorIJ h I I := by
  rw [MinorCalc.minorIJ_mul_of_support _ h I I hh, MinorCalc.minorIJ_mul_of_support _ G I I hG,
    minor_conjTranspose]
end GlobalTheory.CompanionTheory.Ar.PB.SchurCalc
