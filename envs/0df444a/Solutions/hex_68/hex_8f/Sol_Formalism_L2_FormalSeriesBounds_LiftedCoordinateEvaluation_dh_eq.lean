-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.dh_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:06:35.396269+00:00
-- url     : https://prove2.me/submissions/6ca8f65f-38ad-4484-9076-d278d00e6b72

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Theorems.hex_f0.hex_6d.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_group_law_jacobian_eq
import Theorems.hex_4c.hex_25.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_group_law_zero_two_points
import Theorems.hex_39.hex_d6.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_constant_zero_point_third
import Theorems.hex_bc.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_constant_zero_lift_triple
import Theorems.hex_b6.hex_31.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_pderiv_pt_ne
import Theorems.hex_de.hex_27.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_pderiv_pt_same
import Theorems.hex_62.hex_56.Thm_Formalism_L2_FormalSeriesBounds_Agr_trans
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv
import Theorems.hex_91.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_FK_self
import Theorems.hex_28.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_const_ev
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_69.hex_19.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_mul
import Theorems.hex_4c.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sub
import Theorems.hex_13.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sum
import Theorems.hex_56.hex_26.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_points_two
import Theorems.hex_af.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_h_const
import Theorems.hex_d7.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_eval_pair
import Theorems.hex_f8.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_expS
import Theorems.hex_67.hex_49.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_toK_self
import Theorems.hex_59.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pp
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_56.hex_5b.Thm_Formalism_L2_FormalSeriesBounds_eval_points_two
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
theorem _root_.solution (Y : FBChart C V O dd) (m : Fin dd) : Dh Y m = Az Y m - Pm Y m := by
  have hph : Y.B.ph1 = FB.expS C (ev (n := 3) ![pt C dd 0, pt C dd 2] Y.h +
      ev (n := 3) ![pt C dd 1, pt C dd 2] Y.h -
      ev (n := 3) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1), pt C dd 2] Y.h) := by
    have := Y.gauge.ph1
    rwa [toK_self, FK_self] at this
  have hA : Z0 (![pt C (n := 3) dd 0, pt C dd 2] : Fin 2 → Pt C 3 dd) := z0_pp 0 2
  have hB : Z0 (![pt C (n := 3) dd 1, pt C dd 2] : Fin 2 → Pt C 3 dd) := z0_pp 1 2
  have hPP : Z0 (![pt C (n := 3) dd 0, pt C dd 1] : Fin 2 → Pt C 3 dd) := z0_pp 0 1
  have hadd : ∀ j, constantCoeff (addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1) j) = 0 := fun j =>
    const_ev hPP (Y.B.G.const j)
  have hC : Z0 (![addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1), pt C dd 2] : Fin 2 → Pt C 3 dd) :=
    constant_zero_point_third _ hadd
  have hE0 : constantCoeff (ev (n := 3) ![pt C dd 0, pt C dd 2] Y.h + ev (n := 3) ![pt C dd 1, pt C dd 2] Y.h -
      ev (n := 3) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1), pt C dd 2] Y.h) = 0 := by
    rw [map_sub, map_add, const_ev hA (h_const Y), const_ev hB (h_const Y), const_ev hC (h_const Y)]
    simp
  have dA : pderiv C ((1 : Fin 3), m) (ev (n := 3) ![pt C dd 0, pt C dd 2] Y.h) = 0 := by
    rw [pderiv_eval_pair hA]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun j _ => ?_) (Finset.sum_eq_zero fun j _ => ?_)).trans
      (add_zero 0)
    · show _ * pderiv C _ (pt C (n := 3) dd 0 j) = 0
      rw [pderiv_pt_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1), mul_zero]
    · show _ * pderiv C _ (pt C (n := 3) dd 2 j) = 0
      rw [pderiv_pt_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1), mul_zero]
  have dB : pderiv C ((1 : Fin 3), m) (ev (n := 3) ![pt C dd 1, pt C dd 2] Y.h) =
      ev (n := 3) ![pt C dd 1, pt C dd 2] (gk Y m) := by
    rw [pderiv_eval_pair hB]
    refine (congrArg₂ (· + ·) ?_ (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero _)
    · rw [Finset.sum_eq_single m (fun j _ hj => by
          show _ * pderiv C _ (pt C (n := 3) dd 1 j) = 0
          rw [pderiv_pt_same, if_neg hj, mul_zero]) (fun h => absurd (Finset.mem_univ m) h)]
      show _ * pderiv C _ (pt C (n := 3) dd 1 m) = _
      rw [pderiv_pt_same, if_pos rfl, mul_one]
      rfl
    · show _ * pderiv C _ (pt C (n := 3) dd 2 j) = 0
      rw [pderiv_pt_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1), mul_zero]
  have dQ : ∀ k, pderiv C ((1 : Fin 3), m) (addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1) k) =
      ev (n := 3) ![pt C dd 0, pt C dd 1] (pderiv C ((1 : Fin 2), m) (Y.B.G.F k)) := by
    intro k
    show pderiv C ((1 : Fin 3), m) (ev (n := 3) ![pt C dd 0, pt C dd 1] (Y.B.G.F k)) = _
    rw [pderiv_eval_pair hPP]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun j _ => ?_) ?_).trans (zero_add _)
    · show _ * pderiv C _ (pt C (n := 3) dd 0 j) = 0
      rw [pderiv_pt_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1), mul_zero]
    · rw [Finset.sum_eq_single m (fun j _ hj => by
          show _ * pderiv C _ (pt C (n := 3) dd 1 j) = 0
          rw [pderiv_pt_same, if_neg hj, mul_zero]) (fun h => absurd (Finset.mem_univ m) h)]
      show _ * pderiv C _ (pt C (n := 3) dd 1 m) = _
      rw [pderiv_pt_same, if_pos rfl, mul_one]
  have dC : pderiv C ((1 : Fin 3), m) (ev (n := 3) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1), pt C dd 2] Y.h) =
      ∑ k, ev (n := 3) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1), pt C dd 2] (gk Y k) *
        ev (n := 3) ![pt C dd 0, pt C dd 1] (pderiv C ((1 : Fin 2), m) (Y.B.G.F k)) := by
    rw [pderiv_eval_pair hC]
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) (Finset.sum_eq_zero fun j _ => ?_)).trans
      (add_zero _)
    · show _ * pderiv C _ (addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1) k) = _
      rw [dQ k]
      rfl
    · show _ * pderiv C _ (pt C (n := 3) dd 2 j) = 0
      rw [pderiv_pt_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1), mul_zero]

  have hS := constant_zero_lift_triple (C := C) (dd := dd)
  have sB : ∀ f : PS C 2 dd, ev (n := 2) ![P0, 0, P1] (ev (n := 3) ![pt C dd 1, pt C dd 2] f) =
      ev (n := 2) ![0, P1] f := by
    intro f
    rw [ev_ev hB hS]
    congr 1
    funext k j
    fin_cases k
    · exact ev_X hS 1 j
    · exact ev_X hS 2 j
  have sP : ∀ f : PS C 2 dd, ev (n := 2) ![P0, 0, P1] (ev (n := 3) ![pt C dd 0, pt C dd 1] f) =
      ev (n := 2) ![P0, 0] f := by
    intro f
    rw [ev_ev hPP hS]
    congr 1
    funext k j
    fin_cases k
    · exact ev_X hS 0 j
    · exact ev_X hS 1 j
  have sC : ∀ f : PS C 2 dd, ev (n := 2) ![P0, 0, P1]
      (ev (n := 3) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1), pt C dd 2] f) = f := by
    intro f
    rw [ev_ev hC hS]
    have e : (fun k j => ev (n := 2) ![P0, 0, P1]
        ((![addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1), pt C dd 2] : Fin 2 → Pt C 3 dd) k j)) =
        ![P0, P1] := by
      funext k j
      fin_cases k
      · show ev (n := 2) ![P0, 0, P1] (ev (n := 3) ![pt C dd 0, pt C dd 1] (Y.B.G.F j)) = (P0 : Pt C 2 dd) j
        rw [sP, group_law_zero_two_points]
      · exact ev_X hS 2 j
    rw [e]
    exact PartialDerivEval.eval_points_two f
  have hPm : Pm Y m = ev (n := 2) ![0, P1] (gk Y m) - ∑ k, gk Y k * J2 Y.B.G k m := by
    unfold Pm
    rw [hph, pderiv_expS hE0, ← hph, ev_mul hS, Y.B.cocycleLeft_zero_snd, one_mul, map_sub, map_add, dA, dB, dC, zero_add,
      ev_sub hS, sB, ev_sum hS]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ev_mul hS, sC, sP, group_law_jacobian_eq]
  rw [hPm]
  unfold Dh Az
  ring
end Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
