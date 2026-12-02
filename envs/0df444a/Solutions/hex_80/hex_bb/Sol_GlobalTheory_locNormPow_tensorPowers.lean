-- Prove2me | solution 1 for GlobalTheory.locNormPow_tensorPowers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:05:01.020274+00:00
-- url     : https://prove2.me/submissions/49f843ef-e5d1-44ee-91ea-52cf3d32fea3

import Mathlib
import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormPow
import Definitions.hex_f0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalisationTensorPowers
import Theorems.hex_df.hex_45.Thm_Formalism_L2_AlgTh_local_norm_power


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : Formalism.L2.AlgTh.LocNormPow := Formalism.L2.AlgTh.local_norm_power
end GlobalTheory
