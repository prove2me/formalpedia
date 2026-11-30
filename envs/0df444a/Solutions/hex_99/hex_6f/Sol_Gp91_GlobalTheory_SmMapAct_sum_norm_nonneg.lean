-- Prove2me | solution 1 for Gp91.GlobalTheory.SmMapAct.sum_norm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T01:50:42.147199+00:00
-- url     : https://prove2.me/submissions/496b6cfd-668c-41e5-a69c-70cb145ced3d

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_4f.hex_f8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionDiscreteSeriesPropertiesStatement
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_64.hex_83.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_SmoothMapsClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory Gp91.GlobalTheory.SmMapAct
open PI.UpqRep
variable {k r : ℕ}
namespace Gp91.GlobalTheory.SmMapAct
theorem _root_.solution (R : Rep k r) (Ws : List (List (Mx k r))) (v : R.H) :
    0 ≤ (Ws.map fun w => ‖dsigW (k := k) (r := r) R.σ w v‖).sum := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
  exact norm_nonneg _
end Gp91.GlobalTheory.SmMapAct
