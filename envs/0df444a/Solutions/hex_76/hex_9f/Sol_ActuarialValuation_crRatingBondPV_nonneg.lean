-- Prove2me | solution 1 for ActuarialValuation.crRatingBondPV_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @waitingintime
-- created : 2026-10-12T06:27:36.952654+00:00
-- url     : https://prove2.me/submissions/22552ac6-32cd-4bce-9709-7c6fd8e79603

import Mathlib
import Definitions.hex_92.hex_d7.Def_actuarial_crBondPrice
import Definitions.hex_d3.hex_d3.Def_actuarial_crBondYield
import Definitions.hex_42.hex_1c.Def_actuarial_crCreditLossPV
import Definitions.hex_0f.hex_b0.Def_actuarial_crCreditSpread
import Definitions.hex_fa.hex_b6.Def_actuarial_crDebtPayoff
import Definitions.hex_53.hex_4a.Def_actuarial_crDefault
import Definitions.hex_0d.hex_b0.Def_actuarial_crEquityLoss
import Definitions.hex_38.hex_87.Def_actuarial_crEquityPayoff
import Definitions.hex_55.hex_21.Def_actuarial_crExpectedDebt
import Definitions.hex_d5.hex_5f.Def_actuarial_crExpectedEquity
import Definitions.hex_80.hex_5d.Def_actuarial_crRatingBondPV
import Definitions.hex_40.hex_7f.Def_actuarial_crRatingExpectedPay
import Definitions.hex_d9.hex_3d.Def_actuarial_crRatingTwoStep
import Definitions.hex_b8.hex_48.Def_actuarial_crRecoveryPayoff
import Definitions.hex_e9.hex_84.Def_actuarial_crRiskfreeBond
set_option autoImplicit false
noncomputable section
open ActuarialValuation
theorem solution (P : Fin 3 → Fin 3 → ℝ) (i : Fin 3) (cash : Fin 3 → ℝ) (discount : ℝ) (hP : ∀ j, 0≤P i j) (hc : ∀ j, 0≤cash j) (hd : 0≤discount) : 0≤crRatingBondPV P i cash discount := by
  classical

  exact mul_nonneg hd (Finset.sum_nonneg (fun j hj => mul_nonneg (hP j) (hc j)))

#print axioms solution
