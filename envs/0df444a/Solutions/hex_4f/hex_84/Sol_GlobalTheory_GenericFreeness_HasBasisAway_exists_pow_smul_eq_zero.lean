-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.HasBasisAway.exists_pow_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:27:06.83514+00:00
-- url     : https://prove2.me/submissions/2533592b-f7a4-40cb-991b-37d28868eb66

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_62.hex_8f.Thm_GlobalTheory_GenericFreeness_IsBasisAway_exists_basis_tensor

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
namespace GlobalTheory.GenericFreeness
namespace HasBasisAway
theorem _root_.solution {a : R} (h : HasBasisAway a (⊥ : Submodule R M) ⊤)
    (R' : Type*) [CommRing R'] [Nontrivial R'] [Algebra R R'] (ha : IsUnit (algebraMap R R' a))
    [Subsingleton (R' ⊗[R] M)] (m : M) : ∃ n : ℕ, a ^ n • m = 0 := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨b⟩ := hs.exists_basis_tensor R' ha
  obtain rfl : s = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
    b.ne_zero ⟨x, hx⟩ (Subsingleton.elim _ _)
  simpa using hs.2.2 m trivial
end HasBasisAway
end GlobalTheory.GenericFreeness
