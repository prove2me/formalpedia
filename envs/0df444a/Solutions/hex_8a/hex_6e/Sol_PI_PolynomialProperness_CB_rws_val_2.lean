-- Prove2me | solution 2 for PI.PolynomialProperness.CB.rws_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:50:15.235276+00:00
-- url     : https://prove2.me/submissions/659ea3c5-fa78-4fea-a1ce-7c2669ff60d4

import Definitions.hex_ca.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_NsqMulVecLe
import Definitions.hex_e3.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_SecondOrderNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt.C2
noncomputable section
open PI PI.PolynomialProperness PI.PolynomialProperness.CB
theorem solution {m : ℕ} (i : Fin m) (t : Fin (i.val + 1)) : (rws i t).val = t.val := by 
  rfl
