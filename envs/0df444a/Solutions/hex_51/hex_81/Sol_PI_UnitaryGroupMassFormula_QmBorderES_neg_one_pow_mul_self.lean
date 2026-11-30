-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.QmBorderES.neg_one_pow_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T23:17:41.937377+00:00
-- url     : https://prove2.me/submissions/dfe2c13d-62f9-47e1-a0c2-0b47118b9c32

import Definitions.hex_13.hex_7c.Def_Formalism_PeriodIntegrals_QmBorderES
import Definitions.hex_c0.hex_24.Def_Formalism_PeriodIntegrals_QmColExp
import Definitions.hex_2b.hex_58.Def_Formalism_PeriodIntegrals_QmRowExp
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_39.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BorderSignIdentity_SkipOneEqSuccAbove

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QmBorderES
namespace PI.UnitaryGroupMassFormula.QmBorderES
theorem _root_.solution (t : ℕ) : ((-1 : ℤ) ^ t) * ((-1 : ℤ) ^ t) = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
end PI.UnitaryGroupMassFormula.QmBorderES
