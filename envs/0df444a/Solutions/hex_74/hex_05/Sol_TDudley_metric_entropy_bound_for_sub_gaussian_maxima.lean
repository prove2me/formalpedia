-- Prove2me | solution 1 for TDudley.metric_entropy_bound_for_sub_gaussian_maxima
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:06:24.438744+00:00
-- url     : https://prove2.me/submissions/08614ce4-355b-4f64-b929-4e955564df7e

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_6a.hex_29.Thm_TDudley_mgf_max_bound
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul
import Theorems.hex_b4.hex_3c.Thm_sub_gaussian_integrable


set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*} [MeasurableSpace α]
  {M : ℕ} (hM : 0 < M)
  {Y : Fin M → α → ℝ} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
  {μ : Measure α} [IsProbabilityMeasure μ]
  (h_sg : ∀ k, IsSubGaussian (Y k) σ_sq μ) :
  ∫ x, (⨆ k, Y k x) ∂μ ≤ Real.sqrt (2 * σ_sq * Real.log M) := by
  
  have h_max_bound : ∀ t > 0, ∫ x, (⨆ k, Y k x) ∂μ ≤ (Real.log M) / t + σ_sq * t / 2 := by
    intro t ht
    have h_jensen : Real.exp (t * (∫ x, (⨆ k, Y k x) ∂μ)) ≤ ∫ x, Real.exp (t * (⨆ k, Y k x)) ∂μ := by
      by_cases h_integrable : MeasureTheory.Integrable (fun x => ⨆ k, Y k x) μ;
      · have h_jensen : ConvexOn ℝ (Set.univ : Set ℝ) Real.exp := by
          exact convexOn_exp;
        have h_jensen : Real.exp (∫ x, t * (⨆ k, Y k x) ∂μ) ≤ ∫ x, Real.exp (t * (⨆ k, Y k x)) ∂μ := by
          apply_rules [ h_jensen.map_integral_le ];
          · exact Real.continuousOn_exp;
          · exact isClosed_univ;
          · exact Filter.Eventually.of_forall fun x => Set.mem_univ _;
          · exact h_integrable.const_mul t;
          · have h_integrable_exp : ∀ k, MeasureTheory.Integrable (fun x => Real.exp (t * Y k x)) μ := by
              exact fun k => sub_gaussian_integrable (h_sg k) t;
            refine' MeasureTheory.Integrable.mono' ( MeasureTheory.integrable_finsetSum _ fun k _ => h_integrable_exp k ) _ _;
            exact Finset.univ;
            · exact Real.continuous_exp.comp_aestronglyMeasurable ( h_integrable.aestronglyMeasurable.const_mul _ );
            · filter_upwards [ ] with x;
              rcases M with ( _ | _ | M ) <;> simp_all +decide [ Fin.sum_univ_succ ];
              
              have h_exp_sup : Real.exp (t * ⨆ k, Y k x) ≤ ∑ k : Fin (M + 2), Real.exp (t * Y k x) := by
                have h_exp_sup : ∃ k, Y k x = ⨆ k, Y k x := by
                  exact exists_eq_ciSup_of_finite;
                exact le_trans ( by rw [ ← h_exp_sup.choose_spec ] ) ( Finset.single_le_sum ( fun k _ => Real.exp_nonneg ( t * Y k x ) ) ( Finset.mem_univ _ ) );
              exact h_exp_sup.trans_eq ( by rw [ Fin.sum_univ_succ, Fin.sum_univ_succ ] ; simp +decide );
        simpa only [ MeasureTheory.integral_const_mul ] using h_jensen;
      · have h_integrable : ∀ k, MeasureTheory.Integrable (fun x => Y k x) μ := by
          intro k
          have := h_sg k
          obtain ⟨hσ_sq, h_mgf⟩ := this
          have h_integrable : MeasureTheory.Integrable (fun x => Y k x) μ := by
            have := h_mgf.integrable_exp_mul;
            have := this 1;
            refine' MeasureTheory.Integrable.mono' _ _ _;
            exact fun ω => Real.exp ( Y k ω ) + Real.exp ( -Y k ω );
            · exact MeasureTheory.Integrable.add ( by simpa using this ) ( by simpa using ‹∀ t : ℝ, MeasureTheory.Integrable ( fun ω => Real.exp ( t * Y k ω ) ) μ› ( -1 ) );
            · have := h_mgf.aestronglyMeasurable;
              exact this;
            · filter_upwards [ ] with ω using abs_le.mpr ⟨ by linarith [ Real.add_one_le_exp ( Y k ω ), Real.add_one_le_exp ( -Y k ω ), Real.exp_pos ( Y k ω ), Real.exp_pos ( -Y k ω ) ], by linarith [ Real.add_one_le_exp ( Y k ω ), Real.add_one_le_exp ( -Y k ω ), Real.exp_pos ( Y k ω ), Real.exp_pos ( -Y k ω ) ] ⟩
          exact h_integrable;
        have h_integrable : MeasureTheory.Integrable (fun x => ⨆ k, Y k x) μ := by
          refine' MeasureTheory.Integrable.mono' _ _ _;
          refine' fun x => ∑ k, |Y k x|;
          · exact MeasureTheory.integrable_finsetSum _ fun k _ => MeasureTheory.Integrable.abs ( h_integrable k );
          · have h_integrable : ∀ k, MeasureTheory.AEStronglyMeasurable (fun x => Y k x) μ := by
              exact fun k => ( h_integrable k |> MeasureTheory.Integrable.aestronglyMeasurable );
            have h_integrable : ∀ {f : Fin M → α → ℝ}, (∀ k, MeasureTheory.AEStronglyMeasurable (fun x => f k x) μ) → MeasureTheory.AEStronglyMeasurable (fun x => ⨆ k, f k x) μ := by
              intro f hf;
              choose g hg using hf;
              refine' ⟨ fun x => ⨆ k, g k x, _, _ ⟩;
              · exact (Measurable.iSup fun k => (hg k).1.measurable).stronglyMeasurable;
              · filter_upwards [ MeasureTheory.ae_all_iff.2 fun k => hg k |>.2 ] with x hx using by simp +decide [ hx ] ;
            exact h_integrable ‹_›;
          · filter_upwards [ ] with x;
            refine' abs_le.mpr ⟨ _, _ ⟩;
            · exact le_trans ( neg_le_neg ( Finset.single_le_sum ( fun k _ => abs_nonneg ( Y k x ) ) ( Finset.mem_univ ⟨ 0, hM ⟩ ) ) ) ( le_trans ( neg_le_of_abs_le ( by simp +decide ) ) ( le_ciSup ( Finite.bddAbove_range fun k => Y k x ) ⟨ 0, hM ⟩ ) );
            · convert ciSup_le fun k => show Y k x ≤ ∑ k, |Y k x| from le_trans ( le_abs_self _ ) ( Finset.single_le_sum ( fun a _ => abs_nonneg ( Y a x ) ) ( Finset.mem_univ k ) ) using 1;
              exact ⟨ ⟨ 0, hM ⟩ ⟩;
        contradiction;
    
    have h_mgf_bound : ∫ x, Real.exp (t * (⨆ k, Y k x)) ∂μ ≤ M * Real.exp (σ_sq * t^2 / 2) := by
      convert mgf_max_bound hM h_sg t using 1;
    have := Real.log_le_log ( by positivity ) ( h_jensen.trans h_mgf_bound );
    rw [ Real.log_mul ( by positivity ) ( by positivity ), Real.log_exp, Real.log_exp ] at this ; rw [ div_add_div, le_div_iff₀ ] <;> nlinarith;
  by_cases hσ_pos : 0 < σ_sq;
  · by_cases hM_one : M = 1 <;> simp_all +decide [ div_eq_mul_inv ];
    · contrapose! h_max_bound;
      exact ⟨ ( ∫ x, ⨆ k, Y k x ∂μ ) / σ_sq, div_pos h_max_bound hσ_pos, by ring_nf; nlinarith [ mul_inv_cancel₀ hσ_pos.ne' ] ⟩;
    · convert h_max_bound ( Real.sqrt ( 2 * Real.log M / σ_sq ) ) ( by exact Real.sqrt_pos.mpr ( div_pos ( mul_pos zero_lt_two ( Real.log_pos ( mod_cast lt_of_le_of_ne hM ( Ne.symm hM_one ) ) ) ) hσ_pos ) ) using 1 ; ring_nf ; norm_num [ hσ_pos.le, hσ_pos.ne' ] ; ring_nf ; norm_num [ hσ_pos.le, hσ_pos.ne', hM.ne' ] ;
      have hlog_pos : 0 < Real.log M := by
        exact Real.log_pos (mod_cast lt_of_le_of_ne hM (Ne.symm hM_one))
      have hsqrtσ_pos : 0 < Real.sqrt σ_sq := Real.sqrt_pos.mpr hσ_pos
      have hsqrtlog_pos : 0 < Real.sqrt (Real.log M) := Real.sqrt_pos.mpr hlog_pos
      field_simp [hσ_pos.ne', hsqrtσ_pos.ne', hsqrtlog_pos.ne']
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), Real.sq_sqrt hσ_pos.le, Real.sq_sqrt hlog_pos.le]
      ring
  · norm_num [ show σ_sq = 0 by linarith ] at *;
    contrapose! h_max_bound;
    exact ⟨ ( Real.log M + 1 ) / ( ∫ x, ⨆ k, Y k x ∂μ ), div_pos ( add_pos_of_nonneg_of_pos ( Real.log_nonneg ( Nat.one_le_cast.2 hM ) ) zero_lt_one ) h_max_bound, by rw [ div_div_eq_mul_div, div_lt_iff₀ ] <;> nlinarith [ Real.log_nonneg ( Nat.one_le_cast.2 hM ) ] ⟩
end TDudley
