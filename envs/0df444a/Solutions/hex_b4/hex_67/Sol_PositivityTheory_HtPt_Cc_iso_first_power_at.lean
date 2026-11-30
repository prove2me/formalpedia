-- Prove2me | solution 1 for PositivityTheory.HtPt.Cc.iso_first_power_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:58:15.689828+00:00
-- url     : https://prove2.me/submissions/3f339520-e35c-4cef-83af-80606574b786

import Definitions.hex_1a.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CcBase
import Definitions.hex_36.hex_bb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerZeroAt
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_7b.hex_43.Thm_GlobalTheory_GaugeAdjoint_ev_ev
import Theorems.hex_8f.hex_01.Thm_PositivityTheory_HtPt_Cc_act_succ_at
import Theorems.hex_89.hex_7d.Thm_PositivityTheory_HtPt_Cc_act_zero_at
import Theorems.hex_8b.hex_8a.Thm_PositivityTheory_HtPt_Cc_first_power_succ_at
import Theorems.hex_f7.hex_a1.Thm_PositivityTheory_HtPt_Cc_first_power_zero
import Theorems.hex_97.hex_0c.Thm_PositivityTheory_HtPt_Cc_germComp1_germComp1_eq_substitute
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


section
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
namespace PositivityTheory.HtPt.Cc
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB R d O) {l : ℕ}
private theorem ev_ph1_mul_ev_lam_addOf_of_isIso {B B₂ : FB R d O} {φ ψ : Pt R 1 d} {lam : PS R 2 d} (h : IsIso B B₂ φ ψ lam)
    {X Y z : Pt R l d} (hX : Z X) (hY : Z Y) (hz : Z z) :
    ev ![X, Y, z] B₂.ph1 * ev ![addOf B₂.G.F X Y, z] lam
      = ev ![X, z] lam * ev ![Y, z] lam * ev ![comp1 φ X, comp1 φ Y, comp1 φ z] B.ph1 := by
  have hφ : Z φ := h.c₁
  have hb : ZZ ![X, Y, z] := ZZ_cons hX (ZZ_cons hY (ZZ_cons hz ZZ_nil))
  have e := congrArg (ev ![X, Y, z]) h.ph1
  simp only [FGLaw.add] at e
  simp only [ev_mul' hb] at e
  rw [ev_ev hb (ZZ_cons (Z_add B₂.G (Z_pt 0) (Z_pt 1)) (ZZ_cons (Z_pt 2) ZZ_nil)),
    ev_ev hb (ZZ_cons (Z_pt 0) (ZZ_cons (Z_pt 2) ZZ_nil)),
    ev_ev hb (ZZ_cons (Z_pt 1) (ZZ_cons (Z_pt 2) ZZ_nil)),
    ev_ev hb (ZZ_cons (Z_comp1 hφ (Z_pt 0)) (ZZ_cons (Z_comp1 hφ (Z_pt 1)) (ZZ_cons (Z_comp1 hφ (Z_pt 2)) ZZ_nil)))] at e
  simp only [evV_cons, evV_nil, evalPoints_coordinatePoint hb, evalPoints_add hb _ (Z_pt _) (Z_pt _), evalPoints_comp hb _ (Z_pt _)] at e
  simpa using e
private theorem ev_zero_lam_eq_one_of_isIso {B B₂ : FB R d O} {φ ψ : Pt R 1 d} {lam : PS R 2 d} (h : IsIso B B₂ φ ψ lam)
    {z : Pt R l d} (hz : Z z) : ev ![0, z] lam = 1 := by
  have hb : ZZ ![z] := ZZ_cons hz ZZ_nil
  have e := congrArg (ev ![z]) h.ax.1
  rw [ev_ev hb (ZZ_cons Z_zero (ZZ_cons (Z_pt 0) ZZ_nil)), ev_one] at e
  simpa [evV_cons, evV_nil, evalPoints_zero, evalPoints_coordinatePoint hb] using e
end PositivityTheory.HtPt.Cc
end
end

set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cc
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB R d O) {l : ℕ}
namespace PositivityTheory.HtPt.Cc
theorem _root_.solution {B} {B₂ : FB R d O} {φ ψ : Pt R 1 d} {lam : PS R 2 d} (h : IsIso B B₂ φ ψ lam)
    {x z : Pt R l d} (hx : Z x) (hz : Z z) (n : ℕ) :
    ev ![x, z] (pow1 B₂ n) * ev ![comp1 (B₂.A.act (n : O)) x, z] lam =
      ev ![x, z] lam ^ n * ev ![comp1 φ x, comp1 φ z] (pow1 B n) := by
  have hφ : Z φ := h.c₁
  induction n with
  | zero =>
    rw [act_zero_at, ev_zero_lam_eq_one_of_isIso h hz]
    simp only [first_power_zero, ev_one, pow_zero, mul_one]
  | succ n ih =>
    rw [first_power_succ_at B₂ n hx hz, act_succ_at B₂ n hx, first_power_succ_at B n (Z_comp1 hφ hx) (Z_comp1 hφ hz), pow_succ]
    have hP := ev_ph1_mul_ev_lam_addOf_of_isIso h (Z_comp1 (Z_act B₂.A (n : O)) hx) hx hz
    have hc : comp1 φ (comp1 (B₂.A.act (n : O)) x) = comp1 (B.A.act (n : O)) (comp1 φ x) := by
      rw [← germComp1_germComp1_eq_substitute φ (Z_act B₂.A _) hx, h.act, germComp1_germComp1_eq_substitute _ hφ hx]
    rw [hc] at hP
    linear_combination ev ![x, z] (pow1 B₂ n) * hP
      + (ev ![x, z] lam * ev ![comp1 (B.A.act (n : O)) (comp1 φ x), comp1 φ x, comp1 φ z] B.ph1) * ih
end PositivityTheory.HtPt.Cc
