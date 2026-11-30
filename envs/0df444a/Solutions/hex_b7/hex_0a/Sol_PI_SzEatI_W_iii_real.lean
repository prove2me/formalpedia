-- Prove2me | solution 1 for PI.SzEatI.W.iii_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:21:44.50705+00:00
-- url     : https://prove2.me/submissions/c072151a-6c1c-4029-b83b-bae3c0c1baf3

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
theorem _root_.solution (C N1 N2 f Nm lY lp l8 lX : ℝ) (hC : C ≤ f) (hC0 : 0 ≤ C) (hN1 : N1 ≤ Nm) (hN2 : N2 ≤ Nm)
    (hN10 : 0 ≤ N1) (hN20 : 0 ≤ N2) (hY : lY ≤ l8) (hp : lp ≤ lX) (hd0 : 0 ≤ l8 + lX) :
    C * N1 * N2 * (lY + lp) ≤ f * (Nm ^ 2 * (l8 + lX)) := by
  have hf0 : 0 ≤ f := hC0.trans hC
  have hP0 : 0 ≤ C * N1 * N2 := mul_nonneg (mul_nonneg hC0 hN10) hN20
  have hNm0 : 0 ≤ Nm := hN10.trans hN1
  have hP : C * N1 * N2 ≤ f * Nm ^ 2 := by
    calc C * N1 * N2 ≤ f * Nm * Nm :=
          mul_le_mul (mul_le_mul hC hN1 hN10 hf0) hN2 hN20 (mul_nonneg hf0 hNm0)
      _ = f * Nm ^ 2 := by ring
  calc C * N1 * N2 * (lY + lp) ≤ C * N1 * N2 * (l8 + lX) :=
        mul_le_mul_of_nonneg_left (by linarith) hP0
    _ ≤ f * Nm ^ 2 * (l8 + lX) := mul_le_mul_of_nonneg_right hP hd0
    _ = f * (Nm ^ 2 * (l8 + lX)) := by ring
end PI.SzEatI.W
