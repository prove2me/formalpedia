-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.MinorCalc.minor_stepCols_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:10:58.301799+00:00
-- url     : https://prove2.me/submissions/0b724e2a-1802-4696-a37f-1072bf628f12

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Theorems.hex_c7.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_of_card_ne
import Theorems.hex_a1.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_eq_zero_of_row
import Theorems.hex_a8.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_mem_stepCols_block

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {R : Type} [CommRing R] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
theorem _root_.solution {N j : ℕ} {i : Fin N} (hj : j ≤ N) (h : Matrix (Fin N) (Fin N) R)
    (I : Finset (Fin N)) (hd : IsBlockDiag j h) (hI : ¬ IsStepRows N j i I) :
    minorIJ h I (stepCols N j i) = 0 := by
  by_cases e : I.card = (stepCols N j i).card
  · have hs : ¬ I ⊆ if (i : ℕ) + 1 ≤ j then wIdx N j else omIdx N j := fun hs => hI ⟨e, hs⟩
    obtain ⟨a, ha, has⟩ := Finset.not_subset.mp hs
    refine minorIJ_eq_zero_of_row h ha fun c hc => hd a c fun hiff => ?_
    have hb := mem_stepCols_block hj hc
    split_ifs at has hb with h1
    · simp only [wIdx, Finset.mem_filter, Finset.mem_univ, true_and] at has
      have := hiff.mp (not_le.mp has)
      omega
    · simp only [omIdx, Finset.mem_filter, Finset.mem_univ, true_and] at has
      exact has (hiff.mpr hb)
  · exact minorIJ_of_card_ne h e
end GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
