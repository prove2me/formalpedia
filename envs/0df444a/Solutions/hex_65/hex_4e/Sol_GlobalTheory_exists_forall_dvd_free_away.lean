-- Prove2me | solution 1 for GlobalTheory.exists_forall_dvd_free_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:56:44.163137+00:00
-- url     : https://prove2.me/submissions/0b791cd9-a790-46ef-937a-dae3d853a5ef

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_6e.hex_e9.Thm_GlobalTheory_GenericFreeness_HasBasisAway_of_dvd
import Theorems.hex_e0.hex_1a.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free_away
import Theorems.hex_f6.hex_dd.Thm_GlobalTheory_GenericFreeness_exists_hasBasisAway_of_finiteType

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
    ∃ a : R, a ≠ 0 ∧
      ∀ b, a ∣ b → Module.Free (Localization.Away b) (LocalizedModule.Away b M) := by
  obtain ⟨a, ha0, ha⟩ := exists_hasBasisAway_of_finiteType (R := R) (A := S) M
  exact ⟨a, ha0, fun b hb => (ha.of_dvd hb).free_away⟩
end GlobalTheory
