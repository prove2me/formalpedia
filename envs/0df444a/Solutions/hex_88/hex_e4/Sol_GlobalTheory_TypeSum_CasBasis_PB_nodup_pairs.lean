-- Prove2me | solution 1 for GlobalTheory.TypeSum.CasBasis.PB.nodup_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:57:59.441461+00:00
-- url     : https://prove2.me/submissions/7c9f5bf5-7a33-41ca-89c0-79b3483729cb

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_45.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceHermitianOrthonormalBasisMulEqIte

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.PB
variable {n : ℕ}
namespace GlobalTheory.TypeSum.CasBasis.PB
theorem _root_.solution (ε : Fin n → Bool) : (pairs ε false).Nodup :=
  (List.Nodup.product (List.nodup_finRange n) (List.nodup_finRange n)).filter _
end GlobalTheory.TypeSum.CasBasis.PB
