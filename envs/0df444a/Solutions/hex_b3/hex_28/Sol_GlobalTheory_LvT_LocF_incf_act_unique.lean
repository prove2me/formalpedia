-- Prove2me | solution 1 for GlobalTheory.LvT.LocF.incf_act_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:39:17.209817+00:00
-- url     : https://prove2.me/submissions/1e4a6e22-c929-431e-bd49-1152f3766a0b

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Theorems.hex_ac.hex_3a.Thm_GlobalTheory_LvT_LocF_incf_ext
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_LvT_LocF_incf_surj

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
theorem _root_.solution {g : GL (Fin n) Lc.K} {p a b : PP Lc n} (ha : p.IsAct g a) (hb : p.IsAct g b) : a = b := by
  refine incf_ext a b (fun x => ?_) fun x _ => ?_
  · obtain ⟨u, rfl⟩ := incf_surj g x
    rw [(ha u).1, (hb u).1]
  · obtain ⟨u, rfl⟩ := incf_surj g x
    rw [(ha u).2, (hb u).2]
end GlobalTheory.LvT.LocF
