-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.r1sHLin_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:11:43.753896+00:00
-- url     : https://prove2.me/submissions/ae6fa05f-eb93-4ff5-9af5-6a93b6a75027

import Definitions.hex_11.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfTwo
import Definitions.hex_9d.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_CoeffGaugeSquareLowDegree
import Theorems.hex_be.hex_7a.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_Kd_subst
import Theorems.hex_37.hex_37.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_coeff_embedFirstVar
import Theorems.hex_a3.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_coeff_embedSecondVar
import Theorems.hex_39.hex_e8.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_coeff_inV_mul
import Theorems.hex_d7.hex_5b.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_coeff_gaugeSquare_low_degree
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_4f.hex_65.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_alongCv_lin
import Theorems.hex_87.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_ee_00
import Theorems.hex_a9.hex_19.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_sg_lin
import Theorems.hex_5f.hex_44.Thm_Formalism_L2_FormalSeriesBounds_SelfConjGauge_subst_inV
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X
import Theorems.hex_ab.hex_33.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_mul
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_89.hex_b2.Thm_Formalism_L2_FormalSeriesBounds_fin_two_eq_zero_or_eq_one
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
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
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open SelfConjCharts MvPowerSeries
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : GaugeLeadingTermLinear := by
  intro C _ d I _ κ _ X hax x c hx m hm hc
  set a : Fin 2 × κ → MvPowerSeries (Fin 2) C := pairSubst (fun i => inV 0 (x i)) (fun i => inV 1 (c i)) with ha
  have hc0 : ∀ i, PowerSeries.constantCoeff (c i) = 0 := fun i => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hc i 0 (by omega)
  have cc0 : ∀ (j : Fin 2) (f : PowerSeries C), PowerSeries.constantCoeff f = 0 → constantCoeff (inV j f) = 0 := by
    intro j f hf
    rw [← coeff_zero_eq_constantCoeff_apply, ← ee_00]
    fin_cases j
    · show coeff (ee 0 0) (inV 0 f) = 0
      rw [coeff_embedFirstVar, if_pos rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    · show coeff (ee 0 0) (inV 1 f) = 0
      rw [coeff_embedSecondVar, if_pos rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
  have ha0 : ∀ s, constantCoeff (a s) = 0 := by
    rintro ⟨g, i⟩
    rcases fin_two_eq_zero_or_eq_one g with rfl | rfl
    · exact cc0 0 _ (hx i)
    · exact cc0 1 _ (hc0 i)
  have haK : ∀ i, Kd m (a (1, i)) := by
    intro i n j hj
    show coeff (ee n j) (inV 1 (c i)) = 0
    rw [coeff_embedSecondVar]
    split_ifs
    · exact hc i j hj
    · rfl
  have hS := hasSubst_of_constantCoeff_zero ha0
  have hdec : HH X x c = subst a (h2 X) - ∑ i, inV 1 (c i) * inV 0 (alongCv x (X.sg (Pi.single i 1))) := by
    have e1 : subst a (h2 X) = subst a X.h + ∑ i, a (1, i) * subst a (rho (X.sg (Pi.single i 1))) := by
      unfold h2
      rw [subst_add hS]
      congr 1
      rw [← substAlgHom_apply hS, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [substAlgHom_apply hS, subst_mul hS, subst_X hS]
    have e2 : ∀ F : MvPowerSeries κ C, subst a (rho F) = inV 0 (alongCv x F) := by
      intro F
      unfold SelfConjCharts.rho
      rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _) hS]
      simp only [subst_X hS]
      exact SelfConjGauge.subst_inV 0 hx F
    simp only [e2] at e1
    rw [e1]
    show subst a X.h = _
    have : ∀ i, a (1, i) = inV 1 (c i) := fun i => rfl
    simp only [this]
    ring
  have hK2 : Kd (m * 2) (subst a (h2 X)) := Kd_subst ha0 haK (coeff_gaugeSquare_low_degree X hax)
  constructor
  · intro n j hj
    rw [hdec, map_sub, hK2 n j (by omega), map_sum, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_inV_mul, hc i j hj, zero_mul]
  · intro n
    rw [hdec, map_sub, hK2 n m (by omega), map_sum, zero_sub]
    congr 1
    simp only [coeff_inV_mul]
    have hv : (fun i => PowerSeries.coeff m (c i)) =
        fun k => ∑ q, PowerSeries.coeff m (c q) * (Pi.single q (1 : C) : κ → C) k := by
      funext k
      rw [Finset.sum_eq_single k (fun q _ hq => by rw [Pi.single_eq_of_ne (Ne.symm hq), mul_zero])
        (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, mul_one]
    rw [hv, sg_lin, alongCv_lin hx, map_sum]
    simp only [PowerSeries.coeff_smul, smul_eq_mul]
end Formalism.L2.FormalSeriesBounds
