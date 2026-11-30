-- Prove2me | solution 1 for ValueAwareRR.trueOptimal_reversed_loss
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T09:15:26.75934+00:00
-- url     : https://prove2.me/submissions/e36a205c-f773-48ad-8dd3-c77caf3f9aab

import Mathlib
import Definitions.hex_ab.hex_54.Def_ValueAwareRR_ProxyCounterexample
import Theorems.hex_e8.hex_9c.Thm_ValueAwareRR_exactLoss_signReverse
import Theorems.hex_19.hex_b9.Thm_ValueAwareRR_trueOptimal_loss

set_option autoImplicit true
open ValueAwareRR
namespace ValueAwareRR
theorem _root_.solution (m : ℚ) :
    exactLoss m (signReverse trueOptimalOrder) = 50 / 6561 := by
  rw [exactLoss_signReverse, trueOptimal_loss]
end ValueAwareRR
