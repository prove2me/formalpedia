-- Prove2me | solution 1 for PositivityTheory.Xgp.W.dual_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:02:40.562577+00:00
-- url     : https://prove2.me/submissions/6a0223cf-3a19-4eb8-a07e-c559d513e4e8

import Mathlib
import Definitions.hex_1b.hex_fe.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorUpdateColLin
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorColsBEqZero
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N j : ℕ}
namespace PositivityTheory.Xgp.W
theorem _root_.solution {R : Type} [CommRing R] {κ : Type} [Fintype κ] (i : Fin N) (u : κ → Finset (Fin N) → R)
    (u' : Finset (Fin N) → κ → R)
    (hu : ∀ I I', IsStepRows N j i I → IsStepRows N j i I' → ∑ m, u' I m * u m I' = if I = I' then 1 else 0)
    (w : Finset (Fin N) → R) (hw : ∀ I, ¬ IsStepRows N j i I → w I = 0) (I : Finset (Fin N))
    (hI : IsStepRows N j i I) : ∑ m, u' I m * ∑ I', u m I' * w I' = w I := by
  have e1 : ∑ m, u' I m * ∑ I', u m I' * w I' = ∑ I', (∑ m, u' I m * u m I') * w I' := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [e1, Finset.sum_eq_single I]
  · rw [hu I I hI hI, if_pos rfl, one_mul]
  · intro b _ hb
    by_cases hs : IsStepRows N j i b
    · rw [hu I b hI hs, if_neg (Ne.symm hb), zero_mul]
    · rw [hw b hs, mul_zero]
  · simp
end PositivityTheory.Xgp.W
