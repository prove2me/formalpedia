-- Prove2me | solution 1 for GlobalTheory.CommutatorPowerEntry.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:28:28.233302+00:00
-- url     : https://prove2.me/submissions/8e698141-e4bc-4de6-8411-55bf089f6ea0

import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_0d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CommPowEntry
import Theorems.hex_6f.hex_3e.Thm_GlobalTheory_CommutatorPowerEntry_comm_pow_entry
import Theorems.hex_53.hex_bd.Thm_GlobalTheory_CommutatorPowerEntry_comm_trace_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CommutatorPowerEntry
open Finset
namespace GlobalTheory.CommutatorPowerEntry
theorem _root_.solution : ∀ (A : Type) [inst : Ring A] (N : ℕ) (E : Matrix (Fin N) (Fin N) A), GlobalTheory.Alc.GlRel E → ∀ (k : ℕ), (∀ (a b c d : Fin N), E a b * (E ^ k) c d - (E ^ k) c d * E a b = (if b = c then (E ^ k) a d else (0 : A)) - if d = a then (E ^ k) c b else (0 : A)) ∧ ∀ (a b : Fin N), E a b * Matrix.trace (E ^ k) = Matrix.trace (E ^ k) * E a b := by
  intro A _ N E h k
  exact ⟨comm_pow_entry A N E h k, comm_trace_pow A N E h k⟩
end GlobalTheory.CommutatorPowerEntry
