-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_eS_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:43:51.769927+00:00
-- url     : https://prove2.me/submissions/e4846bc4-70f7-4137-a176-df9888917424

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' ν : ℕ} [NeZero ν] (hn : n' = 2 * ν)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (s : Fin n') : (ea_eS hn s).val = s.val := by
  show (((s.val : ℕ) : ZMod (2 * ν))).val = s.val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hn ▸ s.isLt)]
end Formalism.MainNotions.FormalGroupSystem.Pf
