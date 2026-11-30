-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mah_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:16:23.803139+00:00
-- url     : https://prove2.me/submissions/2b6ca99a-15f6-4172-8c52-5362243c8841

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Theorems.hex_13.hex_29.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_add
import Theorems.hex_c7.hex_1f.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_zero_fn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (f : ℕ → ℚ) (j : ℕ) : mah (-f) j = - mah f j := by
  have h := mah_add f (-f) j
  rw [add_neg_cancel] at h
  have h0 : mah (0 : ℕ → ℚ) j = 0 := mah_zero_fn j
  rw [h0] at h
  linarith
end Formalism.MainNotions.G.GLWeightTheory
