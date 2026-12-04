-- Prove2me | solution 1 for Formalism.L2.DIV.RecNums.ofNum_hB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:47:20.975166+00:00
-- url     : https://prove2.me/submissions/09420785-0cbe-4c4b-abbe-3506a6cbb562

import Mathlib
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Theorems.hex_66.hex_b7.Thm_Formalism_L2_DIV_NumDatum_sum_nuPad
import Theorems.hex_4a.hex_94.Thm_Formalism_L2_DIV_NumDatum_sum_phPad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
open Formalism.LatticeIndexTer (ph)
open Formalism.L2.DIV.RecNums
variable (N : NumDatum) {J : Type} [Fintype J] (eJ : J ≃ Fin N.R.m) (δ : Code N) (T : ℕ)
  (Nc lam0 C0 ce Ch Sw C1 : ℝ) (H : N.NumFacts δ Nc lam0 C0 ce Ch Sw C1)
namespace Formalism.L2.DIV.RecNums
theorem _root_.solution (j : J) : (ofNum N eJ δ T Nc lam0 C0 ce Ch Sw C1 H).hB j = N.hB Ch δ ((eJ j).1 + 1) := by
  have hj : (eJ j).1 + 1 ≤ N.R.m + 1 := by have := (eJ j).2; omega
  unfold RecNums.hB NumDatum.hB
  rw [add_assoc]
  congr 1
  · apply Finset.sum_congr rfl
    intro ρ _
    show (∑ i, ph (N.nuPad δ ((eJ j).1 + 1) ρ i)) - (∑ i, N.nuPad δ ((eJ j).1 + 1) ρ i) * N.logOm = _
    unfold NumDatum.kerPlace
    rw [N.sum_phPad δ hj, N.sum_nuPad δ hj]
    try ring
  · show Ch * (N.R.f : ℝ) * (N.Nm : ℝ) ^ 2 * (N.La + (N.R.m : ℝ) ^ 3 * N.sc.L) = _
    ring
end Formalism.L2.DIV.RecNums
