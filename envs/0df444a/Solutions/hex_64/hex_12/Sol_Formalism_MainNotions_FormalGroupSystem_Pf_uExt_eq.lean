-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.uExt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:28:33.710049+00:00
-- url     : https://prove2.me/submissions/4abd5f88-7241-4772-82a9-f0a8f05a1d2f

import Definitions.hex_35.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TminusLinApply
import Definitions.hex_4d.hex_78.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TheoremCIiiMulti
import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (u : ℕ → X.G.Kf) {a : ℕ} (ha : a ∈ Icc 1 X.mm) : uExt X u a = u a := by
  unfold uExt
  rw [if_pos ha]
end Formalism.MainNotions.FormalGroupSystem.Pf
