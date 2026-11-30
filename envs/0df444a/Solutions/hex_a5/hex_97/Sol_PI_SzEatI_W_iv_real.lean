-- Prove2me | solution 1 for PI.SzEatI.W.iv_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:18:41.75593+00:00
-- url     : https://prove2.me/submissions/979a9ad0-efb0-4416-a33c-13896d28e84a

import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
namespace PI.SzEatI.W
theorem _root_.solution (d1 d2 C T f Nm l lp : ℝ) (hC : C ≤ f) (hT : T ≤ f) (hC0 : 0 ≤ C) (hT0 : 0 ≤ T)
    (hl : 0 ≤ l) (hlp : 1 / 2 ≤ lp) :
    d1 * C * Nm ^ 2 * l + d2 * T * l ^ 2 / lp ≤ f * (|d1| * Nm ^ 2 * l + 2 * |d2| * l ^ 2) := by
  have hlp0 : 0 < lp := by linarith
  have hf0 : 0 ≤ f := le_trans hC0 hC
  have hNl : 0 ≤ Nm ^ 2 * l := mul_nonneg (sq_nonneg _) hl
  have t1 : d1 * C * Nm ^ 2 * l ≤ f * (|d1| * Nm ^ 2 * l) := by
    have e1 : d1 * C * Nm ^ 2 * l = (d1 * C) * (Nm ^ 2 * l) := by ring
    have e2 : f * (|d1| * Nm ^ 2 * l) = (|d1| * f) * (Nm ^ 2 * l) := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ hNl
    calc d1 * C ≤ |d1| * C := mul_le_mul_of_nonneg_right (le_abs_self _) hC0
      _ ≤ |d1| * f := mul_le_mul_of_nonneg_left hC (abs_nonneg _)
  have t2 : d2 * T * l ^ 2 / lp ≤ f * (2 * |d2| * l ^ 2) := by
    have hinv : 1 / lp ≤ 2 := (div_le_iff₀ hlp0).2 (by linarith)
    have hinv0 : 0 ≤ 1 / lp := (one_div_pos.2 hlp0).le
    have e1 : d2 * T * l ^ 2 / lp = (d2 * T * l ^ 2) * (1 / lp) := by ring
    rw [e1]
    have hA : d2 * T * l ^ 2 ≤ |d2| * f * l ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg l)
      calc d2 * T ≤ |d2| * T := mul_le_mul_of_nonneg_right (le_abs_self _) hT0
        _ ≤ |d2| * f := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
    have hB : 0 ≤ |d2| * f * l ^ 2 := mul_nonneg (mul_nonneg (abs_nonneg _) hf0) (sq_nonneg _)
    calc (d2 * T * l ^ 2) * (1 / lp) ≤ (|d2| * f * l ^ 2) * (1 / lp) :=
          mul_le_mul_of_nonneg_right hA hinv0
      _ ≤ (|d2| * f * l ^ 2) * 2 := mul_le_mul_of_nonneg_left hinv hB
      _ = f * (2 * |d2| * l ^ 2) := by ring
  calc d1 * C * Nm ^ 2 * l + d2 * T * l ^ 2 / lp
      ≤ f * (|d1| * Nm ^ 2 * l) + f * (2 * |d2| * l ^ 2) := add_le_add t1 t2
    _ = f * (|d1| * Nm ^ 2 * l + 2 * |d2| * l ^ 2) := by ring
end PI.SzEatI.W
