-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.act_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:07:51.042156+00:00
-- url     : https://prove2.me/submissions/1d9d773d-ec68-4c34-b5fb-69b8dec4c56a

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase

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
theorem _root_.solution (a : O) (hx : Z x) (hy : Z y) :
    comp1 (A.act a) (G.add x y) = G.add (comp1 (A.act a) x) (comp1 (A.act a) y) := by
  have := congrArg (ep ![x, y]) (A.hom a)
  (simp (disch := (repeat' with_reducible first | assumption | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | exact ZZ_nil | exact Z_ptPow _ _ | apply Z_add | apply Z_comp1 | apply ZZ_cons | apply Z_ep)) only [evm, eva, evz, evsum, evprod, evpow, ev_one, ev1, ev2, ev3, ep_pt, ep_zero, ep_add, ep_comp1, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] at this)
  exact this
end PositivityTheory.HtPt.Cb
