-- Prove2me | solution 1 for TDudley.expectation_bound_chain_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:07:38.240086+00:00
-- url     : https://prove2.me/submissions/fc5a83e1-16e1-4c65-ae6c-8eeec7fc7129

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_22.hex_11.Thm_TDudley_sub_gaussian_max_abs_bound
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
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
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {T : Set α}
  {X : Ω → α → ℝ}
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) μ)
  (U_curr U_next : Set α)
  (hU_curr_subset : U_curr ⊆ T)
  (hU_next_subset : U_next ⊆ T)
  (hU_next_finite : U_next.Finite)
  (pi_map : α → α)
  (h_pi : ∀ u ∈ U_next, pi_map u ∈ U_curr)
  (eps : ℝ) (h_eps : 0 ≤ eps)
  (h_dist : ∀ u ∈ U_next, dist u (pi_map u) ≤ eps)
  :
  ∫ ω, (⨆ u ∈ U_next, |X ω u - X ω (pi_map u)|) ∂μ ≤ eps * Real.sqrt (2 * Real.log (U_next.ncard)) + eps * Real.sqrt (2 * Real.log 2) := by
    cases' hU_next_finite.exists_finset_coe with F hF;
    by_cases hF_empty : F.Nonempty <;> simp_all +decide;
    · 
      set Y : F → Ω → ℝ := fun u ω => X ω u - X ω (pi_map u);
      
      have h_Y_bound : ∫ ω, (⨆ u : F, |Y u ω|) ∂μ ≤ Real.sqrt (2 * eps^2 * Real.log (2 * F.card)) := by
        have h_Y_bound : ∀ u : F, IsSubGaussian (Y u) (eps^2) μ := by
          intro u
          specialize h_sg u.val (hU_next_subset (hF.subset u.prop)) (pi_map u.val) (hU_curr_subset (h_pi u.val (hF.subset u.prop)));
          refine' ⟨ _, _ ⟩;
          exact sq_nonneg _;
          refine' ⟨ _, fun t => _ ⟩;
          · exact fun t => sub_gaussian_integrable h_sg t;
          · refine' le_trans ( h_sg.choose_spec.2 t ) _;
            exact Real.exp_le_exp.mpr ( by
              gcongr
              exact (sq_le_sq₀ dist_nonneg h_eps).2 (h_dist _ (hF.subset u.2)) );
        convert sub_gaussian_max_abs_bound _ _;
        · exact Eq.symm (Fintype.card_coe F)
        · exact Finset.Nonempty.to_subtype hF_empty
        · exact sq_nonneg eps
        · infer_instance
        · exact fun i => h_Y_bound i
      calc
        ∫ ω, (⨆ u ∈ U_next, |X ω u - X ω (pi_map u)|) ∂μ
            = ∫ ω, (⨆ u : F, |Y u ω|) ∂μ := by
                rw [← hF]
                congr 1 with ω
                have hbdd : BddAbove
                    (Set.range fun u : (↑F : Set α) => |X ω u - X ω (pi_map u)|) := by
                  exact Finite.bddAbove_range _
                have hbot : sSup (∅ : Set ℝ) ≤
                    (⨆ u : (↑F : Set α), |X ω u - X ω (pi_map u)|) := by
                  refine le_trans ?_ (le_ciSup hbdd ⟨hF_empty.choose, hF_empty.choose_spec⟩)
                  simp
                rw [← ciSup_subtype_fun hbdd hbot]
                rfl
        _ ≤ Real.sqrt (2 * eps^2 * Real.log (2 * F.card)) := h_Y_bound
        _ ≤ eps * (Real.sqrt 2 * Real.sqrt (Real.log (U_next.ncard))) +
            eps * (Real.sqrt 2 * Real.sqrt (Real.log 2)) := by
              rw [← hF, Set.ncard_coe_finset]
              have hF_card_pos : 0 < F.card := Finset.card_pos.mpr hF_empty
              have hF_card_ne : (F.card : ℝ) ≠ 0 := by positivity
              have hlogF : 0 ≤ Real.log (F.card : ℝ) := by
                have hone_le_card : (1 : ℝ) ≤ F.card := by
                  exact_mod_cast Nat.succ_le_of_lt hF_card_pos
                exact Real.log_nonneg hone_le_card
              have hlog2 : 0 ≤ Real.log (2 : ℝ) := by positivity
              rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hF_card_ne]
              apply Real.sqrt_le_iff.mpr
              constructor
              · positivity
              · have hsF := Real.sq_sqrt hlogF
                have hs2 := Real.sq_sqrt hlog2
                have hsqrt2 := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
                have hsq :
                    (eps * (Real.sqrt 2 * Real.sqrt (Real.log (F.card : ℝ))) +
                      eps * (Real.sqrt 2 * Real.sqrt (Real.log 2))) ^ 2 =
                      2 * eps ^ 2 * (Real.log (F.card : ℝ) + Real.log 2) +
                        4 * eps ^ 2 *
                    (Real.sqrt (Real.log (F.card : ℝ)) * Real.sqrt (Real.log 2)) := by
                  ring_nf
                  rw [hsF, hs2, hsqrt2]
                  ring
                rw [hsq]
                have hcross : 0 ≤ 4 * eps ^ 2 *
                    (Real.sqrt (Real.log (F.card : ℝ)) * Real.sqrt (Real.log 2)) := by
                  positivity
                nlinarith
    · simp +decide [ ← hF ];
      positivity
end TDudley
