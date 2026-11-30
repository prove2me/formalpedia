-- Prove2me | solution 1 for GlobalTheory.PurityDisc.trace_one_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:07:50.933797+00:00
-- url     : https://prove2.me/submissions/6b6a7dd5-9caa-4816-876d-9aa54038308b

import Mathlib
import Definitions.hex_fe.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfEtaleAtHeightOnePrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurityDisc
open TensorProduct
namespace GlobalTheory.PurityDisc
theorem _root_.solution (R A S : Type) [CommRing R] [CommRing A] [Algebra R A] [CommRing S]
    [Algebra R S] [Module.Free R A] [Module.Finite R A] (a : A) :
    Algebra.trace S (S ⊗[R] A) (1 ⊗ₜ a) = algebraMap R S (Algebra.trace R A a) := by
  rw [Algebra.trace_apply, Algebra.trace_apply, ← LinearMap.trace_baseChange, Algebra.baseChange_lmul]
end GlobalTheory.PurityDisc
