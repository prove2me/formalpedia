-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BalancedFrameGauge.isBalancedGauge_of_canon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:09:02.260073+00:00
-- url     : https://prove2.me/submissions/0f1797bc-85cd-4a07-9585-98f0f15cfc07

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_3d.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BalancedFrameGauge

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
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BalancedFrameGauge
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k]
namespace GlobalTheory.IndefiniteRowSideFullHecke.BalancedFrameGauge
theorem _root_.solution (B : FB R d O) (h : PS k 2 d) (hh : B.IsCanonGauge k h) :
    IsBalancedGauge k B h :=
  ⟨hh.ax0, hh.ax1, hh.ph1, hh.ph2, hh.ad⟩
end GlobalTheory.IndefiniteRowSideFullHecke.BalancedFrameGauge
