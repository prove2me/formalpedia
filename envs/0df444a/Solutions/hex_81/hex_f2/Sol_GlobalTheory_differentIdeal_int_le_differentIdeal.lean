-- Prove2me | solution 1 for GlobalTheory.differentIdeal_int_le_differentIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:41:52.909815+00:00
-- url     : https://prove2.me/submissions/1d068db0-bdb2-4cd0-90ba-07a3c74c1744

import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentIdealSmulMemSpanRational
import Definitions.hex_4c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisStableLatticeRationalSpanInclusions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (K K' : Type) [Field K] [NumberField K] [Field K']
    [NumberField K'] [Algebra K K'] :
    differentIdeal ℤ (𝓞 K') ≤ differentIdeal (𝓞 K) (𝓞 K') := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 K) (𝓞 K')]
  exact Ideal.mul_le_left
end GlobalTheory
