-- Prove2me | solution 1 for ActuarialValuation.crBondPrice_le_riskfree
-- status  : ACCEPTED   (prove)
-- author  : @waitingintime
-- created : 2026-10-12T06:38:26.184308+00:00
-- url     : https://prove2.me/submissions/6143d6fc-59db-4d0e-a601-d7add10d7666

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
theorem solution {m : ℕ} (p : Fin m → ℝ) (assets : Fin m → ℝ) (debt discount : ℝ) (hp : ∀ i, 0≤p i) (hn : (∑ i : Fin m, p i)=1) (hdisc : 0≤discount) : crBondPrice p assets debt discount≤crRiskfreeBond debt discount := by
  classical

  unfold crBondPrice crRiskfreeBond crExpectedDebt crDebtPayoff
  rw [mul_comm debt discount]
  apply mul_le_mul_of_nonneg_left _ hdisc
  calc
    (∑ i : Fin m, p i * min (assets i) debt) ≤ ∑ i : Fin m, p i * debt :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (min_le_right _ _) (hp i))
    _ = debt := by rw [← Finset.sum_mul, hn]; ring

#print axioms solution
