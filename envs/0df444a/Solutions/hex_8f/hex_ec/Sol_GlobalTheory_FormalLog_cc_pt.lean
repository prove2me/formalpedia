-- Prove2me | solution 1 for GlobalTheory.FormalLog.cc_pt
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T13:02:26.017807+00:00
-- url     : https://prove2.me/submissions/56c4859b-b344-400e-9bd1-152ee2cd9063

import Mathlib
import Definitions.hex_06.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ConstantCoeffEv
import Definitions.hex_ee.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalEvSecondPointOfXZero
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt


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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.FormalLog
variable {k : Type} [CommRing k] {d : ℕ}
namespace GlobalTheory.FormalLog
theorem _root_.solution {n : ℕ} (j : Fin n) (i : Fin d) : constantCoeff (pt k (n := n) d j i) = 0 := by
  show constantCoeff (X (j, i) : PS k n d) = 0
  simp
end GlobalTheory.FormalLog
