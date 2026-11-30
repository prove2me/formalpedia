-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.DecInf.one_le_q_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T17:11:48.791598+00:00
-- url     : https://prove2.me/submissions/e4f32765-4759-49e8-9609-d1f42d6076a8

import Definitions.hex_63.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_ProjectionSquareIntegrable
import Definitions.hex_88.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_PsiForPosGelfand
import Definitions.hex_b9.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SquareIntegrableGeneratedVectors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
theorem _root_.solution {ε : Fin n → Bool} (hp : 1 ≤ pOf ε) (hq : 1 ≤ qOf ε) : 1 ≤ S7.q0 ε := by
  unfold S7.q0; exact le_min hp hq
end ReciprocityTheory.ChartRestriction.DS.DecInf
