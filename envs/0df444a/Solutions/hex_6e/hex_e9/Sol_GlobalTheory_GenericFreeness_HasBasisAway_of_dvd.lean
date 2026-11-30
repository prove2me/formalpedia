-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.HasBasisAway.of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:56:18.075351+00:00
-- url     : https://prove2.me/submissions/0a10a150-84cb-4ff9-897b-f5234983562d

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
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {X : Type*} [AddCommGroup X] [Module R X]
namespace GlobalTheory.GenericFreeness
namespace HasBasisAway
theorem _root_.solution {a b : R} {P Q : Submodule R M} (h : HasBasisAway a P Q)
    (hab : a ∣ b) : HasBasisAway b P Q := by
  obtain ⟨s, h1, h2, h3⟩ := h
  obtain ⟨c, rfl⟩ := hab
  refine ⟨s, h1, h2, fun m hm => ?_⟩
  obtain ⟨n, hn⟩ := h3 m hm
  refine ⟨n, ?_⟩
  rw [mul_comm, mul_pow, mul_smul]
  exact smul_mem _ _ hn
end HasBasisAway
end GlobalTheory.GenericFreeness
