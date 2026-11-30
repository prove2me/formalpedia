-- Prove2me | solution 1 for GlobalTheory.EtaleIsolate.isolate_maximal_among_primes_containing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:13:32.623143+00:00
-- url     : https://prove2.me/submissions/e9087d6f-d3fd-45a6-94cc-1a587365c238

import Mathlib
import Definitions.hex_cb.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsolateMaximalAmongPrimesContainingEtale
import Theorems.hex_92.hex_e1.Thm_GlobalTheory_EtaleIsolate_exists_isolating

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EtaleIsolate
namespace GlobalTheory.EtaleIsolate
theorem _root_.solution : ∀ (B D : Type) [CommRing B] [IsDedekindDomain B] [CommRing D] [Algebra B D]
    [Algebra.Etale B D] (f : B), f ≠ 0 → ∀ (Q : Ideal D), Q.IsMaximal →
    ∃ g : D, g ∉ Q ∧ ∀ Q' : Ideal D, Q'.IsPrime → algebraMap B D f ∈ Q' → g ∉ Q' → Q' = Q :=
  fun B D _ _ _ _ _ f hf Q hQ => exists_isolating B D f hf Q hQ
end GlobalTheory.EtaleIsolate
