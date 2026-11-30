-- Prove2me | solution 1 for GlobalTheory.UnipotentLog.exp_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:07:36.695706+00:00
-- url     : https://prove2.me/submissions/cf2381fc-7796-4801-8028-70a86b389856

import Mathlib
import Definitions.hex_22.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpInjectiveCommutingStatement
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpLogSeriesStatement
import Definitions.hex_ce.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentMatrixPowDimEqZeroStatement
import Definitions.hex_d0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentPolynomialInLog
import Theorems.hex_36.hex_aa.Thm_GlobalTheory_T_nilpotent_exp_log_series
import Theorems.hex_4c.hex_b3.Thm_GlobalTheory_T_nilpotent_matrix_pow_dim_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipotentLog
namespace GlobalTheory.UnipotentLog
theorem _root_.solution {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (h : IsNilpotent X) :
    IsNilpotent.exp (lg d X) = 1 + X :=
  GlobalTheory.T.nilpotent_exp_log_series _ d X (GlobalTheory.T.nilpotent_matrix_pow_dim_eq_zero d X h)
end GlobalTheory.UnipotentLog
