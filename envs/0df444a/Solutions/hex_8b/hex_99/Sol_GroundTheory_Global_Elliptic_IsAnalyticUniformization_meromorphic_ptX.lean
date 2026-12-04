-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.IsAnalyticUniformization.meromorphic_ptX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:19:58.084591+00:00
-- url     : https://prove2.me/submissions/aac8cf08-95bc-4f06-8a13-0aef8328b368

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
import Theorems.hex_ed.hex_12.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_analyticAt_ptX_ptY
import Theorems.hex_74.hex_fa.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_exists_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}
namespace GroundTheory.Global.Elliptic
namespace IsAnalyticUniformization
theorem _root_.solution (hg : IsAnalyticUniformization L.lattice g) :
    Meromorphic fun w ↦ ptX (g w) := fun z ↦ by
  by_cases hz : z ∈ L.lattice
  · obtain ⟨U, V, hU, hV, -, -, hev⟩ := hg.exists_chart hz
    exact (hU.meromorphicAt.div hV.meromorphicAt).congr (by
      filter_upwards [hev] with w hw
      exact hw.2.1.symm)
  · exact (hg.analyticAt_ptX_ptY hz).1.meromorphicAt
end IsAnalyticUniformization
end GroundTheory.Global.Elliptic
