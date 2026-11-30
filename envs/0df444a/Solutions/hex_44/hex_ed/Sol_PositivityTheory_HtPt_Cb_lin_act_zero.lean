-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.lin_act_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:54:41.606428+00:00
-- url     : https://prove2.me/submissions/05dafe10-d6d6-4ae8-8b5d-3f2090d6d4e9

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Theorems.hex_3c.hex_cd.Thm_PositivityTheory_HtPt_Cb_add_act
import Theorems.hex_02.hex_99.Thm_PositivityTheory_HtPt_Cb_lin_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ} {l m n : ℕ}
variable {G : FGLaw R d} {O : Type} [CommRing O] (A : OAct O G)
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution : lin (A.act 0) 1 = 0 := by
  have h := congrArg (fun φ => lin φ 1) (A.add_act 0 0)
  simp only [add_zero, lin_add G (Z_act A 0) (Z_act A 0)] at h
  simpa using h
end PositivityTheory.HtPt.Cb
