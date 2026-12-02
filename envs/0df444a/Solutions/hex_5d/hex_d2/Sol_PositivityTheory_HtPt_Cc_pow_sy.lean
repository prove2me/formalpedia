-- Prove2me | solution 1 for PositivityTheory.HtPt.Cc.pow_sy
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:12:56.94085+00:00
-- url     : https://prove2.me/submissions/90f80eb0-0785-4375-b744-49164d655400

import Theorems.hex_8f.hex_01.Thm_PositivityTheory_HtPt_Cc_act_succ_at
import Theorems.hex_89.hex_7d.Thm_PositivityTheory_HtPt_Cc_act_zero_at
import Theorems.hex_8b.hex_8a.Thm_PositivityTheory_HtPt_Cc_first_power_succ_at
import Theorems.hex_f7.hex_a1.Thm_PositivityTheory_HtPt_Cc_first_power_zero
import Theorems.hex_62.hex_ad.Thm_PositivityTheory_HtPt_Cc_second_power_succ_at
import Theorems.hex_7b.hex_64.Thm_PositivityTheory_HtPt_Cc_second_power_zero
import Theorems.hex_3d.hex_83.Thm_PositivityTheory_HtPt_Cc_sy_law_at
import Theorems.hex_ac.hex_b8.Thm_PositivityTheory_HtPt_Cc_symmetric_zero_right_at
import Theorems.hex_9e.hex_1d.Thm_PositivityTheory_HtPt_Cc_eval_identity_two
import Definitions.hex_1a.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CcBase
import Definitions.hex_36.hex_bb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerZeroAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cc
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB R d O) {l : ℕ}
private theorem max_a3b_pow_sy_at (B : FB R d O) {l : ℕ} {x z : Pt R l d}
    (hx : Z x) (hz : Z z) (n : ℕ) :
    ev ![x, z] (pow2 B n) * ev ![x, z] B.sy ^ n =
      ev ![x, comp1 (B.A.act (n : O)) z] B.sy * ev ![z, x] (pow1 B n) := by
  induction n with
  | zero =>
    rw [act_zero_at, symmetric_zero_right_at B hx]
    simp only [second_power_zero, first_power_zero, ev_one, pow_zero, mul_one]
  | succ n ih =>
    rw [second_power_succ_at B n hx hz, first_power_succ_at B n hz hx,
      act_succ_at B n hz, pow_succ]
    have hl := sy_law_at B hx (Z_comp1 (Z_act B.A (n : O)) hz) hz
    linear_combination (ev ![x, comp1 (B.A.act (n : O)) z, z] B.ph2 * ev ![x, z] B.sy) * ih
      + ev ![z, x] (pow1 B n) * hl

theorem solution : ∀ (R : Type) [CommRing R] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O) (n : ℕ), pow2 B n * B.sy ^ n = ev (n := 2) ![pt R d 0, comp1 (B.A.act (n : O)) (pt R d 1)] B.sy * ev (n := 2) ![pt R d 1, pt R d 0] (pow1 B n)  := by
  intro R _ d O _ _ B n
  simpa only [eval_identity_two] using
    max_a3b_pow_sy_at B (Z_pt (R := R) (d := d) (n := 2) 0) (Z_pt 1) n
