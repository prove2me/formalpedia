-- Prove2me | solution 1 for LevyStochCalc.Brownian.Martingale.brownian_quadVar
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:44:15.727509+00:00
-- url     : https://prove2.me/submissions/8bfce0be-3e2f-4938-a28f-a07ae7e6d8b3

import Definitions.hex_1a.hex_ef.Def_LevyStochCalc_Brownian_MartingaleCondExp_F001
import Theorems.hex_47.hex_cd.Thm_LevyStochCalc_Brownian_Martingale_brownianMotion_memLp_2
import Theorems.hex_e0.hex_10.Thm_LevyStochCalc_Brownian_Martingale_brownianMotion_sq_integrable
import Theorems.hex_1d.hex_a8.Thm_LevyStochCalc_Brownian_Martingale_brownian_quadVar_zero_aux
import Theorems.hex_20.hex_28.Thm_LevyStochCalc_Brownian_Martingale_condExp_cross_increment_eq_zero_aux
import Theorems.hex_a8.hex_08.Thm_LevyStochCalc_Brownian_Martingale_condExp_increment_sq_eq_var_aux
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace LevyStochCalc.Brownian.Martingale
universe u
section MartingaleAndQuadVar
variable {Ω : Type u} [MeasurableSpace Ω]
theorem _root_.solution
    {P : Measure Ω} [IsProbabilityMeasure P]
    (W : LevyStochCalc.Brownian.BrownianMotion P) :
    ∃ F : MeasureTheory.Filtration ℝ ‹MeasurableSpace Ω›,
      MeasureTheory.Martingale
        (fun t : ℝ => fun ω : Ω => (W.W t ω)^2 - max t 0) F P := by
  refine ⟨naturalFiltration W, ?_, ?_⟩
  ·                                                                     
    intro t
    have hW := MeasureTheory.Filtration.stronglyAdapted_natural
      (u := W.W) (fun s => (W.measurable_eval s).stronglyMeasurable) t
    have hsq := hW.pow 2
    exact hsq.sub MeasureTheory.stronglyMeasurable_const
  ·                                                      
    intro s t hst
    by_cases hst_eq : s = t
    ·                                                                
      subst hst_eq
      have h_le : (naturalFiltration W).seq s ≤ ‹MeasurableSpace Ω› :=
        (naturalFiltration W).le' s
      have hW := MeasureTheory.Filtration.stronglyAdapted_natural
        (u := W.W) (fun u => (W.measurable_eval u).stronglyMeasurable) s
      have hsq := hW.pow 2
      have h_meas := hsq.sub
        (@MeasureTheory.stronglyMeasurable_const Ω ℝ ((naturalFiltration W).seq s)
          PseudoMetricSpace.toUniformSpace.toTopologicalSpace (max s 0))
      have h_int : MeasureTheory.Integrable (fun ω => (W.W s ω)^2 - max s 0) P :=
        (brownianMotion_sq_integrable W s).sub (MeasureTheory.integrable_const _)
      have h_eq := MeasureTheory.condExp_of_stronglyMeasurable h_le h_meas h_int
      have h_funext :
          (fun t ω => W.W t ω ^ 2 - max t 0) s = W.W s ^ 2 - (fun _ => max s 0) := by
        funext ω; rfl
      rw [h_funext, h_eq]
    ·                                                                       
      have hst_lt : s < t := lt_of_le_of_ne hst hst_eq
      by_cases hs_nn : 0 ≤ s
      swap
      ·                                                                           
        push Not at hs_nn
        have h_max_s_zero : max s 0 = 0 := max_eq_right hs_nn.le
        by_cases ht_nn : 0 ≤ t
        ·                                 
          have h_max_t : max t 0 = t := max_eq_left ht_nn
          have h_le_F : (naturalFiltration W).seq s ≤ (naturalFiltration W).seq 0 :=
            (naturalFiltration W).mono hs_nn.le
          have h_le_F0 : (naturalFiltration W).seq 0 ≤ ‹MeasurableSpace Ω› :=
            (naturalFiltration W).le' 0
          have h_tower := MeasureTheory.condExp_condExp_of_le
            (μ := P) (f := fun ω => (W.W t ω)^2 - max t 0) h_le_F h_le_F0
          have h_inner_zero : P[(fun ω => (W.W t ω)^2 - max t 0)
              | (naturalFiltration W).seq 0] =ᵐ[P] fun _ => 0 := by
            rw [show (fun ω => (W.W t ω)^2 - max t 0)
              = (fun ω => (W.W t ω)^2 - t) from by funext ω; rw [h_max_t]]
            exact brownian_quadVar_zero_aux W ht_nn
          have h_outer_zero :
              P[P[(fun ω => (W.W t ω)^2 - max t 0)
                | (naturalFiltration W).seq 0] | (naturalFiltration W).seq s]
                =ᵐ[P] P[(fun _ => 0 : Ω → ℝ) | (naturalFiltration W).seq s] := by
            exact MeasureTheory.condExp_congr_ae h_inner_zero
          have h_zero_inner := MeasureTheory.condExp_const (μ := P)
            ((naturalFiltration W).le' s) (0 : ℝ)
          have hWs_zero : ∀ᵐ ω ∂P, W.W s ω = 0 := W.negative_zero s hs_nn
          filter_upwards [h_tower, h_outer_zero, hWs_zero]
            with ω h_tower_ω h_outer_ω hWs_ω
          rw [← h_tower_ω, h_outer_ω, h_zero_inner]
          change (0 : ℝ) = (W.W s ω)^2 - max s 0
          rw [hWs_ω, h_max_s_zero]; ring
        ·                                                               
          push Not at ht_nn
          have h_max_t_zero : max t 0 = 0 := max_eq_right ht_nn.le
          have hWs_zero : ∀ᵐ ω ∂P, W.W s ω = 0 := W.negative_zero s hs_nn
          have hWt_zero : ∀ᵐ ω ∂P, W.W t ω = 0 := W.negative_zero t ht_nn
          have h_Mt_ae_zero :
              (fun ω => (W.W t ω)^2 - max t 0) =ᵐ[P] (fun _ : Ω => 0) := by
            filter_upwards [hWt_zero] with ω hω
            rw [hω, h_max_t_zero]; ring
          have h_eq := MeasureTheory.condExp_congr_ae
            (m := (naturalFiltration W).seq s) (μ := P) h_Mt_ae_zero
          have h_const := MeasureTheory.condExp_const (μ := P)
            ((naturalFiltration W).le' s) (0 : ℝ)
          filter_upwards [h_eq, hWs_zero] with ω h_eq_ω hWs_ω
          rw [h_eq_ω, h_const]
          change (0 : ℝ) = (W.W s ω)^2 - max s 0
          rw [hWs_ω, h_max_s_zero]; ring
      have ht_nn : 0 ≤ t := hs_nn.trans hst_lt.le
      let A : Ω → ℝ := fun ω => (W.W s ω)^2 - s
      let B : Ω → ℝ := fun ω => 2 * W.W s ω * (W.W t ω - W.W s ω)
      let C : Ω → ℝ := fun ω => (W.W t ω - W.W s ω)^2 - (t - s)
      have hW_s_memLp : MeasureTheory.MemLp (W.W s) 2 P :=
        brownianMotion_memLp_2 W s
      have h_inc_memLp : MeasureTheory.MemLp
          (fun ω => W.W t ω - W.W s ω) 2 P := by
        have h_int_id_2 : MeasureTheory.MemLp (id : ℝ → ℝ) 2
            (ProbabilityTheory.gaussianReal 0 ⟨t - s, by linarith⟩) :=
          ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := (⟨t - s, by linarith⟩ : NNReal)) 2
        rw [show (fun ω => W.W t ω - W.W s ω)
            = id ∘ (fun ω => W.W t ω - W.W s ω) from rfl]
        rw [← W.increment_gaussian hs_nn hst_lt] at h_int_id_2
        exact (MeasureTheory.memLp_map_measure_iff (by fun_prop)
          ((W.measurable_eval t).sub (W.measurable_eval s)).aemeasurable).mp
          h_int_id_2
      have h_int_A : MeasureTheory.Integrable A P :=
        (brownianMotion_sq_integrable W s).sub (MeasureTheory.integrable_const _)
      have h_int_W_s_mul_inc : MeasureTheory.Integrable
          (fun ω => W.W s ω * (W.W t ω - W.W s ω)) P :=
        hW_s_memLp.integrable_mul h_inc_memLp
      have h_int_B : MeasureTheory.Integrable B P := by
        have : (fun ω => 2 * W.W s ω * (W.W t ω - W.W s ω))
            = (fun ω => 2 * (W.W s ω * (W.W t ω - W.W s ω))) := by
          funext ω; ring
        change MeasureTheory.Integrable
          (fun ω => 2 * W.W s ω * (W.W t ω - W.W s ω)) P
        rw [this]
        exact h_int_W_s_mul_inc.const_mul 2
      have h_int_inc_sq : MeasureTheory.Integrable
          (fun ω => (W.W t ω - W.W s ω)^2) P := by
        have h_pow := h_inc_memLp.integrable_norm_pow (p := 2) (by norm_num)
        convert h_pow using 1
        ext ω
        change (W.W t ω - W.W s ω)^2 = ‖W.W t ω - W.W s ω‖^2
        rw [Real.norm_eq_abs, sq_abs]
      have h_int_C : MeasureTheory.Integrable C P :=
        h_int_inc_sq.sub (MeasureTheory.integrable_const _)
      have h_int_BC : MeasureTheory.Integrable (B + C) P := h_int_B.add h_int_C
      have h_decomp : (fun ω => (W.W t ω)^2 - t) = A + (B + C) := by
        funext ω
        change (W.W t ω)^2 - t = (W.W s ω)^2 - s
          + (2 * W.W s ω * (W.W t ω - W.W s ω)
            + ((W.W t ω - W.W s ω)^2 - (t - s)))
        ring
      have h_max_s : max s 0 = s := max_eq_left hs_nn
      have h_max_t : max t 0 = t := max_eq_left ht_nn
      change P[(fun ω => (W.W t ω)^2 - max t 0) | (naturalFiltration W).seq s]
        =ᶠ[ae P] fun ω => (W.W s ω)^2 - max s 0
      rw [h_max_s, h_max_t]
      rw [h_decomp]
      have h_add1 := MeasureTheory.condExp_add h_int_A h_int_BC
        ((naturalFiltration W).seq s)
      have h_add2 := MeasureTheory.condExp_add h_int_B h_int_C
        ((naturalFiltration W).seq s)
      have h_le : (naturalFiltration W).seq s ≤ ‹MeasurableSpace Ω› :=
        (naturalFiltration W).le' s
      have h_adapt_W_s := MeasureTheory.Filtration.stronglyAdapted_natural
        (u := W.W) (fun u => (W.measurable_eval u).stronglyMeasurable) s
      have h_adapt_A : @MeasureTheory.StronglyMeasurable Ω ℝ _
          ((naturalFiltration W).seq s) A :=
        (h_adapt_W_s.pow 2).sub MeasureTheory.stronglyMeasurable_const
      have h_self_A := MeasureTheory.condExp_of_stronglyMeasurable h_le h_adapt_A h_int_A
      have h_zero_B := condExp_cross_increment_eq_zero_aux W hs_nn hst_lt
      have h_zero_C : P[C | (naturalFiltration W).seq s] =ᵐ[P] fun _ => 0 := by
        have h_C_eq : C = (fun ω => (W.W t ω - W.W s ω)^2) - (fun _ : Ω => t - s) := by
          funext ω; rfl
        change P[C | (naturalFiltration W).seq s] =ᵐ[P] fun _ => 0
        rw [h_C_eq]
        have h_sub := MeasureTheory.condExp_sub h_int_inc_sq
          (MeasureTheory.integrable_const (t - s))
          ((naturalFiltration W).seq s)
        have h_inc_sq := condExp_increment_sq_eq_var_aux W hs_nn hst_lt
        have h_const := MeasureTheory.condExp_const (μ := P) h_le (t - s)
        filter_upwards [h_sub, h_inc_sq] with ω h_sub_ω h_sq_ω
        rw [h_sub_ω, Pi.sub_apply, h_sq_ω]
        change t - s - P[fun _ : Ω => t - s | (naturalFiltration W).seq s] ω = 0
        rw [h_const]
        ring
      filter_upwards [h_add1, h_add2, h_zero_B, h_zero_C]
        with ω h_add1_ω h_add2_ω h_B_ω h_C_ω
      change P[A + (B + C) | (naturalFiltration W).seq s] ω = A ω
      rw [h_add1_ω]
      change P[A | (naturalFiltration W).seq s] ω
        + P[B + C | (naturalFiltration W).seq s] ω = A ω
      rw [h_self_A, h_add2_ω]
      change A ω + (P[B | (naturalFiltration W).seq s] ω
                    + P[C | (naturalFiltration W).seq s] ω) = A ω
      rw [h_B_ω, h_C_ω]
      ring
end MartingaleAndQuadVar
end LevyStochCalc.Brownian.Martingale
