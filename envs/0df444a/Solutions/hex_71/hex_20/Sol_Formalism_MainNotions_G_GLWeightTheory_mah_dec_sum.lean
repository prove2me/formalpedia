-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mah_dec_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:16:18.95864+00:00
-- url     : https://prove2.me/submissions/14c9a155-f5a8-4f5d-83a6-7f5e81278dfe

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Theorems.hex_16.hex_60.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_sum
import Theorems.hex_dc.hex_c0.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_sum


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
theorem _root_.solution {p : ℕ} [Fact p.Prime] {θ s : ℝ} {ι : Type*} (t : Finset ι) (F : ι → ℕ → ℚ)
    (h : ∀ i ∈ t, Dec p θ s (F i)) : Dec p θ s (fun n => ∑ i ∈ t, F i n) := by
  intro j
  rw [mah_sum]
  exact padicGe_sum _ _ fun i hi => h i hi j
end Formalism.MainNotions.G.GLWeightTheory
