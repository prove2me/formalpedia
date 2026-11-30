-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.succ_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:50:43.31492+00:00
-- url     : https://prove2.me/submissions/80542414-8447-4057-b37d-14227b3daaa8

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Theorems.hex_3c.hex_cd.Thm_PositivityTheory_HtPt_Cb_add_act
import Theorems.hex_94.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_Conj_germ_comp1_zero_point_left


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
variable (G : FGLaw R d) {x y z : Pt R n d}
variable {G} {O : Type} [CommRing O] (A : OAct O G)
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution (k : ℕ) (hx : Z x) :
    comp1 (A.act ((k + 1 : ℕ) : O)) x = G.add (comp1 (A.act (k : O)) x) x := by
  rw [Nat.cast_succ, add_act A _ _ hx, A.one_act, germ_comp1_zero_point_left _ hx]
end PositivityTheory.HtPt.Cb
