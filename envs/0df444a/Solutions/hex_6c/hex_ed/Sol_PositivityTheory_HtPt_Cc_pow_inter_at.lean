-- Prove2me | solution 1 for PositivityTheory.HtPt.Cc.pow_inter_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:04:06.623125+00:00
-- url     : https://prove2.me/submissions/17abfc73-9652-477d-99b5-e61621a59abe

import Definitions.hex_1a.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CcBase
import Definitions.hex_36.hex_bb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerZeroAt
import Theorems.hex_2b.hex_14.Thm_PositivityTheory_HtPt_Cc_first_power_zero_at
import Theorems.hex_5c.hex_b7.Thm_PositivityTheory_HtPt_Cc_first_power_add_at
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_8f.hex_01.Thm_PositivityTheory_HtPt_Cc_act_succ_at
import Theorems.hex_89.hex_7d.Thm_PositivityTheory_HtPt_Cc_act_zero_at
import Theorems.hex_62.hex_ad.Thm_PositivityTheory_HtPt_Cc_second_power_succ_at
import Theorems.hex_7b.hex_64.Thm_PositivityTheory_HtPt_Cc_second_power_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply



set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cc
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB R d O) {l : ℕ}
namespace PositivityTheory.HtPt.Cc
theorem _root_.solution {x z : Pt R l d} (hx : Z x) (hz : Z z) (m n : ℕ) :
    ev ![x, z] (pow2 B n) ^ m * ev ![x, comp1 (B.A.act (n : O)) z] (pow1 B m) =
      ev ![x, z] (pow1 B m) ^ n * ev ![comp1 (B.A.act (m : O)) x, z] (pow2 B n) := by
  induction n with
  | zero => rw [act_zero_at, first_power_zero_at B hx, second_power_zero, ev_one, ev_one]; simp
  | succ n ih =>
    have hn : Z (comp1 (B.A.act (n : O)) z) := by (repeat' (first | assumption | exact ZZ_nil | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | apply ZZ_cons | apply Z_comp1 | apply Z_add))
    have hm : Z (comp1 (B.A.act (m : O)) x) := by (repeat' (first | assumption | exact ZZ_nil | exact Z_pt _ | exact Z_zero | exact Z_act _ _ | apply ZZ_cons | apply Z_comp1 | apply Z_add))
    rw [second_power_succ_at B n hx hz, second_power_succ_at B n hm hz, act_succ_at B n hz, pow_succ, mul_pow]
    have h1 := first_power_add_at B hx hn hz m
    linear_combination (-ev ![x, z] (pow2 B n) ^ m) * h1 +
      (ev ![x, z] (pow1 B m) * ev ![comp1 (B.A.act (m : O)) x, comp1 (B.A.act (n : O)) z, z] B.ph2) * ih
end PositivityTheory.HtPt.Cc
