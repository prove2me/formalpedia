-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.deriv_first_power_char_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:19:43.46391+00:00
-- url     : https://prove2.me/submissions/176b79fd-33af-457e-9c53-baf7ca480ac9

import Definitions.hex_d2.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Theorems.hex_3a.hex_87.Thm_PositivityTheory_HtPt_Cb_dcomp_ne
import Theorems.hex_a6.hex_65.Thm_PositivityTheory_HtPt_Cb_dcomp_eq
import Theorems.hex_e3.hex_29.Thm_PositivityTheory_HtPt_Cb_jac_cancel
import Theorems.hex_4e.hex_d6.Thm_PositivityTheory_HtPt_Cb_ev_d_prod
import Theorems.hex_89.hex_c1.Thm_PositivityTheory_HtPt_Cb_d_pow_p
import Theorems.hex_d0.hex_05.Thm_PositivityTheory_HtPt_Cb_d_act_p
import Theorems.hex_df.hex_e0.Thm_PositivityTheory_HtPt_Cb_deriv_first_first_form_zero
import Theorems.hex_e3.hex_d2.Thm_PositivityTheory_HtPt_Cb_deriv_second_first_form_zero
import Theorems.hex_81.hex_a5.Thm_PositivityTheory_HtPt_Cb_d2
import Theorems.hex_0f.hex_41.Thm_PositivityTheory_HtPt_Cb_d3
import Theorems.hex_77.hex_1d.Thm_PositivityTheory_HtPt_Cb_dmul
import Theorems.hex_8b.hex_56.Thm_PositivityTheory_HtPt_Cb_dpt
import Theorems.hex_6b.hex_e0.Thm_PositivityTheory_HtPt_Cb_eval_points_two
import Theorems.hex_50.hex_91.Thm_PositivityTheory_HtPt_Cb_first_power_add
import Theorems.hex_ea.hex_65.Thm_PositivityTheory_HtPt_Cb_germComp1_zero_of_noConstantCoeff
import Theorems.hex_29.hex_eb.Thm_PositivityTheory_HtPt_Cb_p_add_zero
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply


section
noncomputable section
namespace PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
section
variable {R : Type} [CommRing R] {d m n : ℕ}
variable {O : Type} [CommRing O]
variable [StarRing O] (B : FB R d O)
private theorem ev_zero_pderiv_pow1_eq_zero {z : Pt R n d} (hz : Z z) (k : Fin d) (N : ℕ) :
    ev ![(0 : Pt R n d), z] (pderiv R ((0 : Fin 2), k) (pow1 B N)) = 0 := by
  have hb : ZZ ![(0 : Pt R n d), z] := ZZ_cons Z_zero (ZZ_cons hz ZZ_nil)
  unfold pow1
  refine ev_d_prod hb _ _ (fun l => ?_) N
  rw [d3 (Z_comp1 (Z_act B.A _) (Z_pt 0)) (Z_pt 0) (Z_pt 1)]
  simp only [eva hb, evsum hb, evm hb, ev3 hb (Z_comp1 (Z_act B.A _) (Z_pt 0)) (Z_pt 0) (Z_pt 1),
    ep_comp1 _ hb (Z_pt 0), ep_pt hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    germComp1_zero_of_noConstantCoeff (Z_act _ _), deriv_first_first_form_zero B hz, deriv_second_first_form_zero B hz, zero_mul, Finset.sum_const_zero,
    zero_add]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp [dpt, evz hb]
end
end PositivityTheory.HtPt.Cb
end
end

set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d m n : ℕ}
variable {O : Type} [CommRing O]
variable [StarRing O] (B : FB R d O)
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution (p : ℕ) [CharP R p] (j : Fin d) : pderiv R ((0 : Fin 2), j) (pow1 B p) = 0 := by
  have hb : ZZ (n := 2) ![pt R d 0, 0, pt R d 1] :=
    ZZ_cons (Z_pt 0) (ZZ_cons Z_zero (ZZ_cons (Z_pt 1) ZZ_nil))
  refine jac_cancel B.G (Z_pt (R := R) (d := d) (n := 2) 0)
    (fun c => pderiv R ((0 : Fin 2), c) (pow1 B p)) (fun k => ?_) j
  have hadd : ∀ c, pderiv R ((1 : Fin 3), k) (B.G.add (pt R d 0) (pt R d 1) c) =
      ev ![pt R d 0, pt R d 1] (pderiv R ((1 : Fin 2), k) (B.G.F c)) := by
    intro c
    show pderiv R _ (ev ![pt R d 0, pt R d 1] (B.G.F c)) = _
    rw [d2 (Z_pt 0) (Z_pt 1)]
    simp [dpt]
  have hz2 : ∀ c, pderiv R ((1 : Fin 3), k) (pt R d 2 c) = 0 := by
    intro c
    simp [dpt]
  have L : ev ![pt R d 0, (0 : Pt R 2 d), pt R d 1] (pderiv R ((1 : Fin 3), k)
      (ev ![B.G.add (pt R d 0) (pt R d 1), pt R d 2] (pow1 B p) * B.ph1 ^ p)) =
      ∑ c, pderiv R ((0 : Fin 2), c) (pow1 B p) *
        ev ![pt R d 0, (0 : Pt R 2 d)] (pderiv R ((1 : Fin 2), k) (B.G.F c)) := by
    rw [dmul, d_pow_p, mul_zero, add_zero, evm hb, evpow hb, B.cocycleLeft_zero_snd, one_pow, mul_one,
      d2 (Z_add B.G (Z_pt 0) (Z_pt 1)) (Z_pt 2)]
    simp only [hz2, mul_zero, Finset.sum_const_zero, add_zero, evsum hb, evm hb, hadd,
      ev2 hb (Z_add B.G (Z_pt 0) (Z_pt 1)) (Z_pt 2), ev2 hb (Z_pt 0) (Z_pt 1),
      ep_add B.G hb (Z_pt 0) (Z_pt 1), ep_pt hb, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, p_add_zero B.G (Z_pt 0), eval_points_two]
  have hA : pderiv R ((1 : Fin 3), k) (ev ![pt R d 0, pt R d 2] (pow1 B p)) = 0 := by
    rw [d2 (Z_pt 0) (Z_pt 2)]
    simp [dpt]
  have hBq : ev ![pt R d 0, (0 : Pt R 2 d), pt R d 1]
      (pderiv R ((1 : Fin 3), k) (ev ![pt R d 1, pt R d 2] (pow1 B p))) = 0 := by
    rw [d2 (Z_pt 1) (Z_pt 2)]
    simp only [dpt, Prod.mk.injEq, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    simp [dpt]
    rw [ev2 hb (Z_pt 1) (Z_pt 2), ep_pt hb, ep_pt hb]
    simpa using ev_zero_pderiv_pow1_eq_zero B (Z_pt (R := R) (d := d) (n := 2) 1) k p
  have hC : pderiv R ((1 : Fin 3), k) (ev ![comp1 (B.A.act (p : O)) (pt R d 0),
      comp1 (B.A.act (p : O)) (pt R d 1), pt R d 2] B.ph1) = 0 := by
    rw [d3 (Z_comp1 (Z_act B.A _) (Z_pt 0)) (Z_comp1 (Z_act B.A _) (Z_pt 1)) (Z_pt 2)]
    have hq : ZZ (n := 3) ![pt R d 1] := ZZ_cons (Z_pt 1) ZZ_nil
    simp [dcomp_ne (show (0 : Fin 3) ≠ 1 by decide), dcomp_eq, d_act_p, evz hq, hz2]
  have e := congrArg (fun f : PS R 3 d => ev ![pt R d 0, (0 : Pt R 2 d), pt R d 1]
    (pderiv R ((1 : Fin 3), k) f)) (first_power_add R d O B p)
  rw [L, dmul, dmul, hA, hC, zero_mul, zero_add, mul_zero, add_zero, evm hb, evm hb, hBq,
    mul_zero, zero_mul] at e
  exact e
end PositivityTheory.HtPt.Cb
