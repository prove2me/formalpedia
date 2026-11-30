-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mah_decLe_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:18:48.268128+00:00
-- url     : https://prove2.me/submissions/9d96f697-e07b-419e-8f7f-3b419f4441f0

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Theorems.hex_78.hex_77.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_succ
import Theorems.hex_8f.hex_66.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_mono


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
theorem _root_.solution {p : ℕ} {θ s : ℝ} {K : ℕ} {f : ℕ → ℚ} (h : DecLe p θ s (K + 1) f) :
    DecLe p θ (s + θ) K (fwdDiff 1 f) := by
  intro j hj
  rw [← mah_succ]
  refine padicGe_mono (h (j + 1) (by omega)) ?_
  push_cast
  linarith
end Formalism.MainNotions.G.GLWeightTheory
