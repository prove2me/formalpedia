-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.kF_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:11:58.935066+00:00
-- url     : https://prove2.me/submissions/8442cb5d-dc0c-437d-a7d2-2753b0405015

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Theorems.hex_b4.hex_55.Thm_Formalism_MainNotions_flipOneThree_Pf_RhoL_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (X : Dat) (K : Cst) (R : RS X.p X.n') (al be : X.TT → ℕ) : X.kF K R al be ≤ 1 := by
  unfold Dat.kF
  refine csInf_le ⟨0, fun x hx => hx.1⟩ ⟨zero_le_one, ?_⟩
  rw [sub_self, zero_mul]
  exact RhoL_zero R _ _ _ _ le_rfl
end Formalism.MainNotions.flipOneThree.Pf
