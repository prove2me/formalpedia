-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.highest_weight_module_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:05.739137+00:00
-- url     : https://prove2.me/submissions/d1f537ea-9897-4cbe-93f3-7455afe8575f

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_f2.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightModuleBounds
import Theorems.hex_64.hex_77.Thm_Formalism_MainNotions_G_GLWeightTheory_v2rep_Umon_Y
import Theorems.hex_1a.hex_e0.Thm_Formalism_MainNotions_G_GLWeightTheory_v2rep_Y_Good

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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution : HighestWeightModuleWeightBounds := by
  intro K V _ _ _ _ n _ E hR mu v hv u hu
  obtain ⟨k, hk⟩ := v2rep_Umon_Y E hR mu v hv u hu 0 v (Submodule.mem_span_singleton_self v)
  exact v2rep_Y_Good E hR mu v hv k hk
end Formalism.MainNotions.G.GLWeightTheory
