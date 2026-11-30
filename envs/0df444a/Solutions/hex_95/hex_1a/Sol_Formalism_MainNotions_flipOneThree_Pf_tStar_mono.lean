-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.tStar_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:34:46.332275+00:00
-- url     : https://prove2.me/submissions/8de38763-8a90-487e-9e1c-3bb7da90f4e9

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Theorems.hex_8a.hex_b3.Thm_Formalism_MainNotions_flipOneThree_Pf_initial_level_mono_weights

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
theorem _root_.solution (X : Dat) (K : Cst) {al be al' be' : X.TT → ℕ} (ha : ∀ s, al s ≤ al' s)
    (hb : ∀ s, be s ≤ be' s) : X.tStar K al be ≤ X.tStar K al' be' := by
  unfold Dat.tStar
  exact Nat.ceil_mono (by linarith [initial_level_mono_weights X K ha hb])
end Formalism.MainNotions.flipOneThree.Pf
