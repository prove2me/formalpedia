-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.HasBasisAway.free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:14:18.126052+00:00
-- url     : https://prove2.me/submissions/d73ad5b3-cf4a-4cc6-a912-df650fa38629

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_d2.hex_24.Thm_GlobalTheory_GenericFreeness_IsBasisAway_linearIndepOn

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
theorem _root_.solution (h : HasBasisAway (1 : R) (⊥ : Submodule R M) ⊤) :
    Module.Free R M := by
  obtain ⟨s, hs⟩ := h
  refine .of_basis (Module.Basis.mk hs.linearIndepOn ?_)
  intro m _
  obtain ⟨n, hn⟩ := hs.2.2 m trivial
  simpa using hn
end HasBasisAway
end GlobalTheory.GenericFreeness
