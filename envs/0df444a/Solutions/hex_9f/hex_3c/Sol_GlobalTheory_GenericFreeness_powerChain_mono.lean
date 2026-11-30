-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.powerChain_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:53:55.046966+00:00
-- url     : https://prove2.me/submissions/d2fd0b11-08d3-41f0-880d-241674e28f80

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {T : Type*} [CommRing T] [Algebra R T]
  {M : Type*} [AddCommGroup M] [Module R M] [Module T M] [IsScalarTower R T M]
namespace GlobalTheory.GenericFreeness
theorem _root_.solution (t : Module.End T M) (N : Submodule T M) : Monotone (powerChain t N) :=
  monotone_nat_of_le_succ fun _ => le_sup_left
end GlobalTheory.GenericFreeness
