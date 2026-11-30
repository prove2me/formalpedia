-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.initial_level_mono_weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:23:19.9825+00:00
-- url     : https://prove2.me/submissions/35ef9f17-94f1-461d-be9e-26bb84596c5b

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Theorems.hex_d4.hex_21.Thm_Formalism_MainNotions_flipOneThree_Pf_ex_mono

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
theorem _root_.solution (X : Dat) (K : Cst) {al be al' be' : X.TT → ℕ} (ha : ∀ s, al s ≤ al' s) (hb : ∀ s, be s ≤ be' s) :
    X.t0 K al be ≤ X.t0 K al' be' := by
  unfold Dat.t0 t0I t0G4
  gcongr
  all_goals first | exact ex_mono hb _ | exact ex_mono ha _
end Formalism.MainNotions.flipOneThree.Pf
