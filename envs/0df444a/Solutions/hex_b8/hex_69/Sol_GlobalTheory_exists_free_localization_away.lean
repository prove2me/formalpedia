-- Prove2me | solution 1 for GlobalTheory.exists_free_localization_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:34:05.224437+00:00
-- url     : https://prove2.me/submissions/bab591f1-fe98-44c8-a30a-120ef7d34e1a

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_9b.hex_fb.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free_of_isLocalizedModule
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
    [Algebra.FiniteType R S] :
    ∃ a : R, a ≠ 0 ∧ Module.Free (Localization.Away a)
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a))) := by
  obtain ⟨a, ha0, ha⟩ := exists_hasBasisAway_of_finiteType (R := R) (A := S) S
  exact ⟨a, ha0, ha.free_of_isLocalizedModule (.powers a) (Submonoid.mem_powers a) _
    (IsScalarTower.toAlgHom R S
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a)))).toLinearMap⟩
end GlobalTheory
