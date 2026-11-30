-- Prove2me | solution 1 for PositivityTheory.RgHe3.mem_span_of_frobenius_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:57:01.955218+00:00
-- url     : https://prove2.me/submissions/0cea1993-2c03-4a33-beea-778ab897fd43

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
import Definitions.hex_63.hex_c4.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_FrobeniusSpanDescent_CasimirAndRootBounds
import Theorems.hex_69.hex_6b.Thm_PositivityTheory_RgHe3_DescentAux_main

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
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
namespace PositivityTheory.RgHe3
theorem _root_.solution : SqId → KIrrEx → Drop → Descent := by
  unfold Descent ForAlg
  intro hSq hK hD n ε M _ _ E hE hU N hN μ L R τ s J hR hτ hs hJ y hyN hy0 hyK hyHW
  exact DescentAux.main hSq hK hD hE hU N hN μ L R τ s J _ hR hτ hJ le_rfl J le_rfl L y hyN hy0
    hyK hyHW (fun a => by simpa using hs a) (by simp)
end PositivityTheory.RgHe3
