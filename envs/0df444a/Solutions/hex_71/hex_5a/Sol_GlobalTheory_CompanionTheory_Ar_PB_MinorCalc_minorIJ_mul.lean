-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.MinorCalc.minorIJ_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:09:10.52218+00:00
-- url     : https://prove2.me/submissions/5a7d1c08-45c2-4d35-953a-8c821403ad92

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Theorems.hex_c7.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_of_card_ne
import Theorems.hex_b1.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_mul_of_card
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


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
theorem _root_.solution (T h : Matrix (Fin N) (Fin N) R) (I J : Finset (Fin N)) :
    minorIJ (T * h) I J = ∑ I', minorIJ T I I' * minorIJ h I' J := by
  by_cases e : I.card = J.card
  · rw [minorIJ_mul_of_card T h I J I.card rfl e.symm]
    have h1 : ∑ I' : Finset (Fin N), minorIJ T I I' * minorIJ h I' J =
        ∑ I' ∈ Finset.univ.filter (fun I' : Finset (Fin N) => I'.card = I.card),
          minorIJ T I I' * minorIJ h I' J := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
      have hc : s.card ≠ I.card := fun hc => hs (by simp [hc])
      rw [minorIJ_of_card_ne T (Ne.symm hc), zero_mul]
    rw [h1]
    exact (Finset.sum_subtype (Finset.univ.filter fun I' : Finset (Fin N) => I'.card = I.card)
      (p := fun s : Finset (Fin N) => s.card = I.card) (fun s => by simp)
      (fun I' => minorIJ T I I' * minorIJ h I' J)).symm
  · rw [minorIJ_of_card_ne _ e]
    symm
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : I.card = s.card
    · rw [minorIJ_of_card_ne h (fun h' => e (hs.trans h')), mul_zero]
    · rw [minorIJ_of_card_ne T hs, zero_mul]
end GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
