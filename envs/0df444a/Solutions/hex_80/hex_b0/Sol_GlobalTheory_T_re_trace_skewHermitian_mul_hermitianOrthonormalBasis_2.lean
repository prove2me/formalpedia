-- Prove2me | solution 2 for GlobalTheory.T.re_trace_skewHermitian_mul_hermitianOrthonormalBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:09:03.641266+00:00
-- url     : https://prove2.me/submissions/5e27da3a-48ae-45a0-8306-83eb80c4b006

import Mathlib
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceSkewHermitianMulHermitianOrthonormalBasis
import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_3c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceSkewHermitianMulHermitianOrthonormalBasisStatement
import Theorems.hex_d1.hex_4a.Thm_GlobalTheory_TypeSum_CasBasis_re_trace_kB_mul_pB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (i : Fin (kList ε).length) (b : Fin (pList ε).length), (trace (kB ε i * pB ε b)).re = 0 := by
  first | exact @GlobalTheory.TypeSum.CasBasis.re_trace_kB_mul_pB | exact GlobalTheory.TypeSum.CasBasis.re_trace_kB_mul_pB | (intros; apply GlobalTheory.TypeSum.CasBasis.re_trace_kB_mul_pB <;> assumption)
end _root_.GlobalTheory.T
