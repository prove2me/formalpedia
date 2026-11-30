-- Prove2me | solution 1 for GlobalTheory.exists_free_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:07:23.243081+00:00
-- url     : https://prove2.me/submissions/bfdcf160-18b9-4fef-a6be-59f355cefd1c

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_65.hex_4e.Thm_GlobalTheory_exists_forall_dvd_free_away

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
open GenericFreeness
variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
namespace GlobalTheory
theorem _root_.solution (S : Type*) [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] (M : Type*) [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [Module.Finite S M] :
    ∃ a : R, a ≠ 0 ∧ Module.Free (Localization.Away a) (LocalizedModule.Away a M) := by
  obtain ⟨a, ha0, ha⟩ := exists_forall_dvd_free_away R S M
  exact ⟨a, ha0, ha a dvd_rfl⟩
end GlobalTheory
