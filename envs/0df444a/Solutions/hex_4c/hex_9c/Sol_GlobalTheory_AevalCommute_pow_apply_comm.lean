-- Prove2me | solution 1 for GlobalTheory.AevalCommute.pow_apply_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:54:28.712695+00:00
-- url     : https://prove2.me/submissions/27b7a3fd-4415-4724-9122-9664238ffa83

import Mathlib
import Definitions.hex_96.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalApplyComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AevalCommute
namespace GlobalTheory.AevalCommute
theorem _root_.solution {O : Type} [CommRing O] {k : Type} [Field k] [Algebra O k]
    {M V : Type} [AddCommGroup M] [Module O M] [AddCommGroup V] [Module k V]
    (J : M →+ V) (ν : Module.End O M) (μ : Module.End k V)
    (hνμ : ∀ y : M, J (ν y) = μ (J y)) (n : ℕ) (y : M) :
    J ((ν ^ n) y) = (μ ^ n) (J y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hνμ]
end GlobalTheory.AevalCommute
