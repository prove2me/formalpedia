-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.restGcA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:23:00.076082+00:00
-- url     : https://prove2.me/submissions/25bb0116-5df8-4202-9158-6904381478ce

import Definitions.hex_98.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DworkExponentialRestrictions
import Definitions.hex_1f.hex_65.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExpansionAllPlacesOfPlace
import Theorems.hex_23.hex_7b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_mul
import Theorems.hex_89.hex_1b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_neg
import Theorems.hex_c0.hex_11.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_C
import Theorems.hex_71.hex_23.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_subst_ren
import Theorems.hex_85.hex_5f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_subst
import Theorems.hex_b8.hex_fe.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_psubst
import Theorems.hex_b2.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_map_ren
import Theorems.hex_a7.hex_00.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_expK
import Theorems.hex_25.hex_32.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_IntR_ren
import Theorems.hex_3b.hex_b2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_expK_sum
import Theorems.hex_de.hex_a0.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_Gt_sigma
import Theorems.hex_28.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_Gt_const
import Theorems.hex_ab.hex_cb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_hhA_eq
import Theorems.hex_d2.hex_5b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_coordZA_eq
import Theorems.hex_db.hex_c9.Thm_Formalism_FG_SolveVAux_low_add
import Theorems.hex_04.hex_a6.Thm_Formalism_FG_SolveVAux_low_mono
import Theorems.hex_c4.hex_56.Thm_Formalism_FG_SolveVAux_low_mul
import Theorems.hex_70.hex_3c.Thm_Formalism_FG_SolveVAux_low_mul_sub
import Theorems.hex_07.hex_cf.Thm_Formalism_FG_SolveVAux_low_neg
import Theorems.hex_14.hex_21.Thm_Formalism_FG_SolveVAux_low_one_iff
import Theorems.hex_e4.hex_18.Thm_Formalism_FG_SolveVAux_low_pow
import Theorems.hex_45.hex_d9.Thm_Formalism_FG_SolveVAux_low_sub
import Theorems.hex_5d.hex_9b.Thm_Formalism_FG_SolveVAux_low_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3c.hex_ba.Thm_Formalism_InvariantFactorPaths_G7_eq_of_low
import Theorems.hex_74.hex_11.Thm_Formalism_LT_InvIntP_low_zero
import Theorems.hex_91.hex_21.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_IntR_prod
import Theorems.hex_a2.hex_93.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_coordZA_const
import Theorems.hex_19.hex_b3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_coordZ_const
import Theorems.hex_9e.hex_57.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_hhS_const
import Theorems.hex_c6.hex_fa.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_ren_const
import Theorems.hex_4b.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_tOf_const
import Theorems.hex_75.hex_8a.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_charZero_K__9d0b17a94d72


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser eq_of_low)
open Formalism.FG.SolveVAux (Low low_zero low_mono low_add low_sub low_neg low_mul low_pow low_one_iff low_mul_sub)
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime]
variable (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hG : RestGc p) : RestGcA X := by
  intro c hc j K' _ _ vp hvp μ h0 h1
  have hcz := charZero_K' p K'
  choose u hu V hV hEq using fun v : X.Pl => hG (X.std v).five_le c hc (X.G.P.n' v) (NN X.G.P.m X.t j)
    (NN X.G.P.m X.t (j + 1)) (X.std v).two_le (X.std v).even (X.om v) K' vp hvp μ h0 h1
  refine ⟨u, hu, ∏ v, ren (fun z => (⟨v, z⟩ : X.ZA j)) (V v),
    IntR_prod _ _ fun v _ => th_IntR_ren _ (hV v), ?_⟩
  have hT0 := th_tOf_const vp μ h0 (X.coordZA K' j) (coordZA_const X K' j)
  have hT := MvPowerSeries.hasSubst_of_constantCoeff_zero hT0
  have hmG : ∀ v : X.Pl, MvPowerSeries.constantCoeff (MvPowerSeries.map (algebraMap (K0 p) K')
      (Gt p (Eidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1))) (wK p c) (wK p (sigW p c)))) = 0 := by
    intro v
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, th_Gt_const, map_zero]
  have e1 : expK (-(MvPowerSeries.map (algebraMap (K0 p) K') (Gt p (X.EA j) (wK p c) (wK p (sigW p c))))) =
      ∏ v : X.Pl, ren (Sum.map (Sigma.mk v) (Sigma.mk v)) (expK (-(MvPowerSeries.map (algebraMap (K0 p) K')
        (Gt p (Eidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1))) (wK p c) (wK p (sigW p c)))))) := by
    rw [th_Gt_sigma, map_sum, ← Finset.sum_neg_distrib, th_expK_sum]
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [th_ren_expK _ (by rw [map_neg, hmG v, neg_zero]), th_ren_neg, th_map_ren]
    · intro v _
      rw [map_neg, th_map_ren, th_ren_const _ (hmG v), neg_zero]
  rw [e1, ← MvPowerSeries.coe_substAlgHom hT, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [MvPowerSeries.coe_substAlgHom hT, th_subst_ren _ hT]
  have e2 : (fun k => tOf vp μ (X.coordZA K' j) (Sum.map (Sigma.mk v) (Sigma.mk v) k)) =
      fun k => ren (fun z => (⟨v, z⟩ : X.ZA j)) (tOf vp μ (coordZ (X.om v) K' 1) k) := by
    funext k
    unfold tOf
    rw [th_coordZA_eq, th_ren_psubst _ (coordZ_const (X.om v) K' 1 k)]
  rw [e2, ← th_ren_subst _ (MvPowerSeries.hasSubst_of_constantCoeff_zero
    (th_tOf_const vp μ h0 _ (coordZ_const (X.om v) K' 1))), hEq v, th_ren_mul,
    th_ren_expK _ (by rw [map_neg, map_mul, hhS_const, mul_zero, neg_zero]), th_ren_neg, th_ren_mul, th_ren_C,
    th_hhA_eq]
end Formalism.MainNotions.FormalGroupSystem.Pf
