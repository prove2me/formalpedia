-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.germI_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:41:54.696438+00:00
-- url     : https://prove2.me/submissions/274b41da-b57d-4596-a38d-6ba3ddb4cf88

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_3f.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_add
import Theorems.hex_4c.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sub
import Theorems.hex_69.hex_19.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_mul
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_28.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_const_ev
import Theorems.hex_09.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_sum
import Theorems.hex_6b.hex_78.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_C_mul
import Theorems.hex_dd.hex_1c.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_pderiv
import Theorems.hex_cd.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_ev
import Theorems.hex_67.hex_49.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_toK_self
import Theorems.hex_91.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_FK_self
import Theorems.hex_f8.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_expS
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt
import Theorems.hex_c5.hex_d8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_constant_zero_first_two_points
import Theorems.hex_f5.hex_65.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_integral_first_two_points
import Theorems.hex_59.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pp
import Theorems.hex_29.hex_b4.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_first_two_points_first
import Theorems.hex_3d.hex_33.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_first_two_points_middle
import Theorems.hex_e5.hex_be.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_killE
import Theorems.hex_78.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_last_eval_of_independent
import Theorems.hex_d3.hex_5f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_last_eval_first_two
import Theorems.hex_99.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sgP
import Theorems.hex_af.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_h_const
import Theorems.hex_36.hex_87.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_const_addOf

noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
private theorem p2mCheckedPointCoeff {n : ℕ} (k : Fin n) (i : Fin dd) : constantCoeff (pt C dd k i) = 0 := constantCoeff_X _
private theorem p2mCheckedThirdPoint (A : Pt C 3 dd) (hA0 : ∀ j, constantCoeff (A j) = 0) : Z0 (![A, pt C dd 2] : Fin 2 → Pt C 3 dd) := by
  intro k i; fin_cases k
  · exact hA0 i
  · exact p2mCheckedPointCoeff _ _
#print axioms p2mCheckedPointCoeff
#print axioms p2mCheckedThirdPoint
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (Y : FBChart C V O dd) : GermISt Y := by
  intro v hv
  have hE := constant_zero_first_two_points (C := C) (dd := dd)
  have hF3 : ∀ j, ev (n := 2) (![pt C dd 0, pt C dd 1, 0] : Fin 3 → Pt C 2 dd)
      (addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1) j) = addOf Y.B.G.F (pt C (n := 2) dd 0) (pt C dd 1) j := by
    intro j
    unfold addOf
    rw [ev_ev (z0_pp 0 1) hE]
    congr 1
    funext k i; fin_cases k
    · exact eval_first_two_points_first i
    · exact eval_first_two_points_middle i
  have hd3 : ∀ i j, pderiv C ((2 : Fin 3), i) (addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1) j) = 0 :=
    fun i j => pderiv_last_eval_first_two i (Y.B.G.F j)
  have hd0 : ∀ i j, pderiv C ((2 : Fin 3), i) (pt C (n := 3) dd 0 j) = 0 := fun i j => pderiv_X_of_ne (by simp)
  have hd1 : ∀ i j, pderiv C ((2 : Fin 3), i) (pt C (n := 3) dd 1 j) = 0 := fun i j => pderiv_X_of_ne (by simp)
  have hph : Y.B.ph1 = FB.expS C (ev (n := 3) ![pt C dd 0, pt C dd 2] Y.h + ev (n := 3) ![pt C dd 1, pt C dd 2] Y.h -
      ev (n := 3) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1), pt C dd 2] Y.h) := by
    have := Y.gauge.ph1; rwa [toK_self, FK_self] at this
  have hg : constantCoeff (ev (n := 3) ![pt C dd 0, pt C dd 2] Y.h + ev (n := 3) ![pt C dd 1, pt C dd 2] Y.h -
      ev (n := 3) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1), pt C dd 2] Y.h) = 0 := by
    rw [map_sub, map_add, const_ev (_root_.Formalism.L2.FormalSeriesBounds.PartialDerivEval.p2mCheckedThirdPoint _ (z0_pt 0)) (h_const Y),
      const_ev (_root_.Formalism.L2.FormalSeriesBounds.PartialDerivEval.p2mCheckedThirdPoint _ (z0_pt 1)) (h_const Y), const_ev (_root_.Formalism.L2.FormalSeriesBounds.PartialDerivEval.p2mCheckedThirdPoint _ (const_addOf Y 0 1)) (h_const Y)]
    simp
  have hi : ∀ i, ev (n := 2) (![pt C dd 0, pt C dd 1, 0] : Fin 3 → Pt C 2 dd) (pderiv C ((2 : Fin 3), i) Y.B.ph1) =
      ev (n := 2) ![pt C dd 0, 0] (pderiv C ((1 : Fin 2), i) Y.h) + ev (n := 2) ![pt C dd 1, 0] (pderiv C ((1 : Fin 2), i) Y.h) -
        ev (n := 2) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1), 0] (pderiv C ((1 : Fin 2), i) Y.h) := by
    intro i
    rw [hph, pderiv_expS hg, ← hph, ev_mul hE, Y.B.cocycleLeft_zero_thd, one_mul, map_sub, map_add, ev_sub hE, ev_add hE,
      pderiv_last_eval_of_independent _ (z0_pt 0) i (hd0 i), pderiv_last_eval_of_independent _ (z0_pt 1) i (hd1 i), pderiv_last_eval_of_independent _ (const_addOf Y 0 1) i (hd3 i),
      killE _ _ (z0_pt 0) eval_first_two_points_first, killE _ _ (z0_pt 1) eval_first_two_points_middle, killE _ _ (const_addOf Y 0 1) hF3]
  have key : ev (n := 2) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1)] (Y.sgP v) - ev (n := 2) ![pt C dd 0] (Y.sgP v) -
      ev (n := 2) ![pt C dd 1] (Y.sgP v) =
      ∑ i, MvPowerSeries.C (v i) * ev (n := 2) (![pt C dd 0, pt C dd 1, 0] : Fin 3 → Pt C 2 dd) (pderiv C ((2 : Fin 3), i) Y.B.ph1) := by
    rw [ev_sgP Y v _ (const_addOf Y 0 1), ev_sgP Y v _ (z0_pt 0), ev_sgP Y v _ (z0_pt 1)]
    simp only [hi, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [key]
  exact intS_sum _ fun i _ => intS_C_mul (hv i) (intS_ev hE integral_first_two_points (intS_pderiv Y.intPh1 _))
end Formalism.L2.FormalSeriesBounds
