-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_eS_posAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:32:37.024351+00:00
-- url     : https://prove2.me/submissions/27e6503e-2d6d-46bd-b3c9-7fe2c4140757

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
theorem _root_.solution (s : Fin n') (k : ℕ) : ea_eS hn (posAdd s k) = ea_eS hn s + (k : ZMod (2 * ν)) := by
  subst hn
  show (((s.val + k) % (2 * ν) : ℕ) : ZMod (2 * ν)) = (s.val : ZMod (2 * ν)) + k
  rw [ZMod.natCast_mod, Nat.cast_add]
end Formalism.MainNotions.FormalGroupSystem.Pf
