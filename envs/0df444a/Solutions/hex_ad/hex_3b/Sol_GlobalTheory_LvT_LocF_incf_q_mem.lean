-- Prove2me | solution 1 for GlobalTheory.LvT.LocF.incf_q_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:14:30.056687+00:00
-- url     : https://prove2.me/submissions/3e46e8a9-6c39-4dd9-94ef-4ebf411ca325

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Theorems.hex_27.hex_72.Thm_GlobalTheory_LvT_LocF_incf_q_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open GlobalTheory.LvT.LocF
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.LocF
theorem _root_.solution (L : Submodule Lc.O (Fin n → Lc.K)) {x : Fin n → Lc.K} (h : x ∈ L) : (q : Lc.K) • x ∈ L := by
  rw [incf_q_smul]; exact L.smul_mem _ h
end GlobalTheory.LvT.LocF
