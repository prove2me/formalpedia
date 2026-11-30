-- Prove2me | solution 1 for GlobalTheory.FormalLog.ez_F
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T13:09:51.826635+00:00
-- url     : https://prove2.me/submissions/45d10915-ead4-43e3-8a30-65b8f8855fdd

import Mathlib
import Definitions.hex_ee.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalEvSecondPointOfXZero
import Definitions.hex_0d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalFamilyConstantCoeffZeroZeroSecondVar
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_69.hex_bb.Thm_GlobalTheory_FormalLog_cz1
import Theorems.hex_6e.hex_0a.Thm_GlobalTheory_FormalLog_czFF
import Theorems.hex_aa.hex_d0.Thm_GlobalTheory_FormalLog_ev_ev
import Theorems.hex_8c.hex_81.Thm_GlobalTheory_FormalLog_ev_pt
import Theorems.hex_57.hex_2b.Thm_GlobalTheory_FormalLog_formalGroupLaw_ev_x_zero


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
variable (G : FGLaw k d)
namespace GlobalTheory.FormalLog
theorem _root_.solution (h : PS k 1 d) : ev (n := 1) ![pt k d 0, 0] (ev (n := 2) ![G.F] h) = h := by
  rw [ev_ev cz1 (czFF G)]
  conv_rhs => rw [← ev_pt h]
  congr 1
  funext j c
  fin_cases j
  exact formalGroupLaw_ev_x_zero G c
end GlobalTheory.FormalLog
