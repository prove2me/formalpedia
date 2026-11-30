-- Prove2me | solution 1 for Formalism.ExponentWindows.G.graded_fourth_first_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:12:27.276471+00:00
-- url     : https://prove2.me/submissions/8aa10483-8a86-4387-af61-64a8f2b3d6c6

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_e0.hex_f5.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_k2iii_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace Formalism.ExponentWindows.G
theorem _root_.solution : ExistsConstOfInvariantMod := by
  intro LL Ks Δ D _ _ _ _ _ Lev ℓ s hℓ h1 hV Fil f hδ hγ
  exact k2iii_core Lev ℓ s hℓ h1 hV (fun i => Fil (-i)) f hδ hγ
end Formalism.ExponentWindows.G
