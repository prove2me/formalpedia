-- Prove2me | solution 1 for Formalism.TruncatedSeriesCounting.R9.pow_mem_span_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:47:38.047315+00:00
-- url     : https://prove2.me/submissions/5492ec43-8389-4370-89ac-63978dbdab94

import Definitions.hex_5b.hex_14.Def_Formalism_TruncatedSeriesCounting_LengthQuotientLeOfPowSMul
import Definitions.hex_72.hex_d9.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_TruncZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.R9
namespace Formalism.TruncatedSeriesCounting.R9
theorem _root_.solution : TruncZero := by
  intro R _ u π₀ q ℓ M η y hM hη
  rw [Ideal.mem_span_singleton']
  refine ⟨u ^ y * π₀ ^ (y - M) * q ^ ((ℓ - 1) * y - η), ?_⟩
  have h1 : π₀ ^ y = π₀ ^ (y - M) * π₀ ^ M := by rw [← pow_add, Nat.sub_add_cancel hM]
  have h2 : q ^ ((ℓ - 1) * y) = q ^ ((ℓ - 1) * y - η) * q ^ η := by
    rw [← pow_add, Nat.sub_add_cancel hη]
  rw [mul_pow, mul_pow, ← pow_mul, h1, h2]
  ring
end Formalism.TruncatedSeriesCounting.R9
