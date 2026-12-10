-- Prove2me | solution 1 for QMaxCutSDP.Rounding.expected_ge_sdp
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T03:52:35.121645+00:00
-- url     : https://prove2.me/submissions/eaf95967-f979-4ef9-a394-626b4397330d

import Mathlib
import Definitions.hex_8c.hex_0f.Def_QMaxCutSDP_Rounding_Model
import Theorems.hex_f8.hex_32.Thm_QMaxCutSDP_Rounding_lemma_3
import Theorems.hex_42.hex_75.Thm_QMaxCutSDP_Rounding_eq_19
import Theorems.hex_42.hex_08.Thm_QMaxCutSDP_Rounding_eq_21_24
import Theorems.hex_96.hex_38.Thm_QMaxCutSDP_Rounding_final_min
import Theorems.hex_91.hex_f0.Thm_QMaxCutSDP_Rounding_lemma_5
import Theorems.hex_4f.hex_4d.Thm_QMaxCutSDP_Rounding_lemma_6

open Matrix MeasureTheory ProbabilityTheory

namespace QMaxCutSDPPortExp

open QMaxCutSDP.Rounding

private instance stdGaussian_isProbabilityMeasure (N : ℕ) :
    IsProbabilityMeasure (QMaxCutSDP.Rounding.stdGaussian N) := by
  unfold QMaxCutSDP.Rounding.stdGaussian
  infer_instance

private lemma dotProduct_continuous {N : ℕ} (u : SDPVector N) :
    Continuous (fun r : SDPVector N => u ⬝ᵥ r) := by
  unfold dotProduct
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)

private lemma measurable_bits {n N : ℕ} (v : SDPVec n N) (a : Fin 3) :
    Measurable (fun r : SDPVector N => bits v a r) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold bits
  have hmeas : MeasurableSet {r : SDPVector N | 0 < v.vi i a ⬝ᵥ r} :=
    (isOpen_lt continuous_const (dotProduct_continuous (v.vi i a))).measurableSet
  exact Measurable.ite hmeas measurable_const measurable_const

private lemma integrable_comp_bits {n N : ℕ} (v : SDPVec n N) (a : Fin 3)
    (F : BitString n → ℝ) :
    Integrable (fun r : SDPVector N => F (bits v a r)) (QMaxCutSDP.Rounding.stdGaussian N) := by
  have hmeas : Measurable (fun r : SDPVector N => F (bits v a r)) :=
    (measurable_of_finite F).comp (measurable_bits v a)
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun z : BitString n => ‖F z‖)
  refine Integrable.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall fun r => ?_)
  exact Finset.le_sup' (fun z : BitString n => ‖F z‖) (Finset.mem_univ (bits v a r))

private lemma measurableSet_cutEvent {n N : ℕ} (v : SDPVec n N) (a : Fin 3) (i j : Fin n) :
    MeasurableSet {r : SDPVector N | bits v a r i ≠ bits v a r j} := by
  have h1 : Measurable (fun r : SDPVector N => bits v a r i) :=
    (measurable_pi_apply i).comp (measurable_bits v a)
  have h2 : Measurable (fun r : SDPVector N => bits v a r j) :=
    (measurable_pi_apply j).comp (measurable_bits v a)
  exact (measurableSet_eq_fun h1 h2).compl

private lemma gammaE_symm {n N : ℕ} (v : SDPVec n N) (hv : IsSFeasible v)
    {i j : Fin n} (hij : i ≠ j) : gammaE v i j = gammaE v j i := by
  have hve : vEdge v i j = vEdge v j i := by
    unfold vEdge
    exact Finset.sum_congr rfl fun a _ => hv.2.2.2.2.2.2.2.2 i j a hij
  unfold gammaE; rw [hve]

private lemma thetaE_symm {n N : ℕ} (G : SimpleGraph (Fin n)) (v : SDPVec n N) (hv : IsSFeasible v) :
    ∀ i j : Fin n, G.Adj i j → thetaE v i j = thetaE v j i := by
  intro i j hadj
  unfold thetaE
  rw [gammaE_symm v hv (G.ne_of_adj hadj)]

private lemma thetaE_range {n N : ℕ} (v : SDPVec n N) (i j : Fin n) :
    0 ≤ thetaE v i j ∧ thetaE v i j ≤ Real.pi / 4 := by
  unfold thetaE
  have hpos : 0 ≤ Real.exp (-alpha0 * max (gammaE v i j) 0) := (Real.exp_pos _).le
  have h1 : 0 ≤ Real.arccos (Real.exp (-alpha0 * max (gammaE v i j) 0)) := Real.arccos_nonneg _
  have h2 : Real.arccos (Real.exp (-alpha0 * max (gammaE v i j) 0)) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr hpos
  constructor <;> linarith

private lemma cos_two_thetaE {n N : ℕ} (v : SDPVec n N) (i k : Fin n) :
    Real.cos (2 * thetaE v i k) = Real.exp (-alpha0 * max (gammaE v i k) 0) := by
  unfold thetaE
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hlo : -1 ≤ Real.exp (-alpha0 * max (gammaE v i k) 0) := by
    linarith [Real.exp_pos (-alpha0 * max (gammaE v i k) 0)]
  have hhi : Real.exp (-alpha0 * max (gammaE v i k) 0) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have ha : 0 ≤ alpha0 := by norm_num [alpha0]
    have hm : 0 ≤ max (gammaE v i k) 0 := le_max_right _ _
    nlinarith
  exact Real.cos_arccos hlo hhi

private lemma sin_two_thetaE {n N : ℕ} (v : SDPVec n N) (i j : Fin n) :
    Real.sin (2 * thetaE v i j) = Real.sqrt (1 - Real.exp (-2 * alpha0 * max (gammaE v i j) 0)) := by
  unfold thetaE
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_arccos, ← Real.exp_nat_mul]
  congr 3; push_cast; ring

private lemma gammaE_bounds {n N : ℕ} (v : SDPVec n N) (hv : IsSFeasible v)
    {i j : Fin n} (hij : i ≠ j) :
    -1 ≤ gammaE v i j ∧ gammaE v i j ≤ 1 := by
  set x := v.v0 + vEdge v i j
  have hx : x ⬝ᵥ x = 4 := (lemma_3 v hv).1 i j hij |>.2
  have hv0 : v.v0 ⬝ᵥ v.v0 = 1 := hv.1
  have hsub : 0 ≤ (x - (2 : ℝ) • v.v0) ⬝ᵥ (x - (2 : ℝ) • v.v0) :=
    Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hadd : 0 ≤ (x + (2 : ℝ) • v.v0) ⬝ᵥ (x + (2 : ℝ) • v.v0) :=
    Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have h1 : (x - (2 : ℝ) • v.v0) ⬝ᵥ (x - (2 : ℝ) • v.v0) = 8 - 4 * (x ⬝ᵥ v.v0) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hx, hv0, dotProduct_comm v.v0 x]; ring
  have h2 : (x + (2 : ℝ) • v.v0) ⬝ᵥ (x + (2 : ℝ) • v.v0) = 8 + 4 * (x ⬝ᵥ v.v0) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hx, hv0, dotProduct_comm v.v0 x]; ring
  have hγ : gammaE v i j = -(x ⬝ᵥ v.v0) / 2 := by
    unfold gammaE
    change -(x ⬝ᵥ v.v0) / (Real.sqrt (x ⬝ᵥ x) * Real.sqrt (v.v0 ⬝ᵥ v.v0)) = -(x ⬝ᵥ v.v0) / 2
    rw [hx, hv0, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_one, mul_one]
  rw [hγ]
  constructor <;> linarith

private lemma neighborProduct_ge_exp_neg_alpha0 {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : SDPVec n N) (hv : IsSFeasible v) (i j : Fin n) :
    Real.exp (-alpha0) ≤ neighborProduct G (thetaE v) i j := by
  unfold neighborProduct
  have hprod :
      ∏ k ∈ (G.neighborFinset i).erase j, Real.cos (2 * thetaE v i k) =
        ∏ k ∈ (G.neighborFinset i).erase j, Real.exp (-alpha0 * max (gammaE v i k) 0) :=
    Finset.prod_congr rfl fun k _ => cos_two_thetaE v i k
  rw [hprod, ← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp]
  have hsum_le : ∑ k ∈ (G.neighborFinset i).erase j, max (gammaE v i k) 0 ≤ 1 := by
    have h1 : ∑ k ∈ (G.neighborFinset i).erase j, max (gammaE v i k) 0 ≤
        ∑ k ∈ G.neighborFinset i, max (gammaE v i k) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ => le_max_right _ _
    have h2 : ∑ k ∈ G.neighborFinset i, max (gammaE v i k) 0 =
        ∑ k ∈ positiveNeighbors G v i, gammaE v i k := by
      unfold positiveNeighbors
      rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset i) (fun k => 0 < gammaE v i k)]
      have hzero :
          ∑ k ∈ (G.neighborFinset i).filter (fun k => ¬ 0 < gammaE v i k), max (gammaE v i k) 0 = 0 :=
        Finset.sum_eq_zero fun k hk => max_eq_right (not_lt.mp (Finset.mem_filter.mp hk).2)
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun k hk => max_eq_left (Finset.mem_filter.mp hk).2.le
    linarith [(eq_21_24 G v hv).1 i]
  have ha : 0 ≤ alpha0 := by norm_num [alpha0]
  nlinarith

private lemma alphaGW_nonneg : 0 ≤ alphaGW := by
  unfold alphaGW
  refine le_csInf ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
  rintro y ⟨t, ⟨_, ht2⟩, rfl⟩
  exact div_nonneg (div_nonneg (Real.arccos_nonneg t) Real.pi_pos.le) (by linarith)

private lemma expected_edge_ge {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : SDPVec n N) (hv : IsSFeasible v) {i j : Fin n} (hadj : G.Adj i j) :
    (0.562 : ℝ) * ((1 / 4 : ℝ) * ((v.v0 - vEdge v i j) ⬝ᵥ v.v0)) ≤
      (1 / 3 : ℝ) * ∑ a : Fin 3,
        ∫ r, (star (outState G (bits v a r) (thetaE v)) ⬝ᵥ
          (hEdge i j *ᵥ outState G (bits v a r) (thetaE v))).re ∂QMaxCutSDP.Rounding.stdGaussian N := by
  have hij : i ≠ j := G.ne_of_adj hadj
  set γ : ℝ := gammaE v i j
  obtain ⟨hγ_lo, hγ_hi⟩ := gammaE_bounds v hv hij
  have hcontrib : (1 / 4 : ℝ) * ((v.v0 - vEdge v i j) ⬝ᵥ v.v0) = (1 + γ) / 2 := by
    rw [(eq_19 v hv i j hij).2]; ring
  rw [hcontrib]
  have hθsym := thetaE_symm G v hv
  have hθrng : ∀ u w, G.Adj u w → 0 ≤ thetaE v u w ∧ thetaE v u w ≤ Real.pi / 4 :=
    fun u w _ => thetaE_range v u w
  set A : ℝ := neighborProduct G (thetaE v) i j
  set B : ℝ := neighborProduct G (thetaE v) j i
  set c_edge : ℝ := 1 + Real.sin (2 * thetaE v i j) * (A + B) + A * B
  have hA_ge : Real.exp (-alpha0 * (1 - max γ 0)) ≤ A := by
    rcases le_or_gt 0 γ with h0 | hneg
    · rw [max_eq_left h0]
      exact ((eq_21_24 G v hv).2 i j hadj h0 hγ_hi).1
    · rw [max_eq_right hneg.le, sub_zero, mul_one]
      exact neighborProduct_ge_exp_neg_alpha0 G v hv i j
  have hB_ge : Real.exp (-alpha0 * (1 - max γ 0)) ≤ B := by
    rcases le_or_gt 0 γ with h0 | hneg
    · rw [max_eq_left h0]
      exact ((eq_21_24 G v hv).2 i j hadj h0 hγ_hi).2
    · rw [max_eq_right hneg.le, sub_zero, mul_one]
      exact neighborProduct_ge_exp_neg_alpha0 G v hv j i
  have hA_nn : 0 ≤ A := le_trans (Real.exp_pos _).le hA_ge
  have hB_nn : 0 ≤ B := le_trans (Real.exp_pos _).le hB_ge
  have hsin_eq : Real.sin (2 * thetaE v i j) = Real.sqrt (1 - Real.exp (-2 * alpha0 * max γ 0)) :=
    sin_two_thetaE v i j
  have hsin_nn : 0 ≤ Real.sin (2 * thetaE v i j) := hsin_eq ▸ Real.sqrt_nonneg _
  have hc_nn : 0 ≤ c_edge := by dsimp [c_edge]; positivity
  by_cases hγ_eq : γ = -1
  · rw [hγ_eq, show (1 + (-1 : ℝ)) / 2 = 0 by ring, mul_zero]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => integral_nonneg fun r => ?_)
    have hlem6 := lemma_6 G (bits v a r) (thetaE v) hθsym hθrng i j hadj
    change (0 : ℝ) ≤ _
    by_cases hcut : bits v a r i ≠ bits v a r j
    · rw [if_pos hcut] at hlem6; dsimp [c_edge, A, B] at hc_nn; linarith
    · rw [if_neg hcut] at hlem6; linarith
  · have h1γ_pos : 0 < 1 + γ := by
      have hgt : -1 < γ := lt_of_le_of_ne hγ_lo (Ne.symm hγ_eq)
      linarith
    have hint_a : ∀ a : Fin 3,
        ((QMaxCutSDP.Rounding.stdGaussian N) {r | bits v a r i ≠ bits v a r j}).toReal * (c_edge / 4) ≤
          ∫ r, (star (outState G (bits v a r) (thetaE v)) ⬝ᵥ
            (hEdge i j *ᵥ outState G (bits v a r) (thetaE v))).re
            ∂QMaxCutSDP.Rounding.stdGaussian N := by
      intro a
      let E_cut : Set (SDPVector N) := {r | bits v a r i ≠ bits v a r j}
      have hE_meas : MeasurableSet E_cut := measurableSet_cutEvent v a i j
      have hpt : ∀ r : SDPVector N,
          E_cut.indicator (fun _ => c_edge / 4) r ≤
            (star (outState G (bits v a r) (thetaE v)) ⬝ᵥ
              (hEdge i j *ᵥ outState G (bits v a r) (thetaE v))).re := by
        intro r
        have hlem6 := lemma_6 G (bits v a r) (thetaE v) hθsym hθrng i j hadj
        by_cases hp : r ∈ E_cut
        · rw [Set.indicator_of_mem hp]
          have hne : bits v a r i ≠ bits v a r j := hp
          rw [if_pos hne] at hlem6
          change c_edge / 4 ≤ _; dsimp [c_edge, A, B]; linarith
        · rw [Set.indicator_of_notMem hp]
          have hne : ¬ (bits v a r i ≠ bits v a r j) := hp
          rw [if_neg hne] at hlem6; linarith
      have hint_lhs : Integrable (E_cut.indicator fun _ => c_edge / 4)
          (QMaxCutSDP.Rounding.stdGaussian N) :=
        (integrable_const (c_edge / 4)).indicator hE_meas
      have hint_rhs : Integrable (fun r => (star (outState G (bits v a r) (thetaE v)) ⬝ᵥ
            (hEdge i j *ᵥ outState G (bits v a r) (thetaE v))).re)
          (QMaxCutSDP.Rounding.stdGaussian N) :=
        integrable_comp_bits v a fun z =>
          (star (outState G z (thetaE v)) ⬝ᵥ (hEdge i j *ᵥ outState G z (thetaE v))).re
      have hle := integral_mono hint_lhs hint_rhs hpt
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, Measure.real] at hle
      exact hle
    have havg :
        ((1 / 3 : ℝ) * ∑ a : Fin 3,
          ((QMaxCutSDP.Rounding.stdGaussian N) {r | bits v a r i ≠ bits v a r j}).toReal) * (c_edge / 4) ≤
          (1 / 3 : ℝ) * ∑ a : Fin 3,
            ∫ r, (star (outState G (bits v a r) (thetaE v)) ⬝ᵥ
              (hEdge i j *ᵥ outState G (bits v a r) (thetaE v))).re
              ∂QMaxCutSDP.Rounding.stdGaussian N := by
      rw [mul_assoc, Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hint_a a) (by norm_num)
    have hprob_step :
        alphaGW / 3 * (2 + γ) * (c_edge / 4) ≤
          (1 / 3 : ℝ) * ∑ a : Fin 3,
            ∫ r, (star (outState G (bits v a r) (thetaE v)) ⬝ᵥ
              (hEdge i j *ᵥ outState G (bits v a r) (thetaE v))).re
              ∂QMaxCutSDP.Rounding.stdGaussian N :=
      le_trans (mul_le_mul_of_nonneg_right (lemma_5 G v hv i j hadj) (by linarith)) havg
    have hc_ge :
        1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * max γ 0)) *
            Real.exp (-alpha0 * (1 - max γ 0)) +
          Real.exp (-2 * alpha0 * (1 - max γ 0)) ≤ c_edge := by
      have hAB_sum : 2 * Real.exp (-alpha0 * (1 - max γ 0)) ≤ A + B := by linarith
      have hAB_prod : Real.exp (-2 * alpha0 * (1 - max γ 0)) ≤ A * B := by
        have hsq : Real.exp (-alpha0 * (1 - max γ 0)) * Real.exp (-alpha0 * (1 - max γ 0)) ≤ A * B :=
          mul_le_mul hA_ge hB_ge (Real.exp_pos _).le hA_nn
        rwa [← Real.exp_add, show -alpha0 * (1 - max γ 0) + -alpha0 * (1 - max γ 0) =
          -2 * alpha0 * (1 - max γ 0) by ring] at hsq
      have hmid :
          2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * max γ 0)) * Real.exp (-alpha0 * (1 - max γ 0)) ≤
            Real.sin (2 * thetaE v i j) * (A + B) := by
        rw [hsin_eq]
        have h := mul_le_mul_of_nonneg_left hAB_sum
          (Real.sqrt_nonneg (1 - Real.exp (-2 * alpha0 * max γ 0)))
        linarith
      dsimp [c_edge]; linarith
    have hratio : (0.562 : ℝ) ≤ (alphaGW / 6) * c_edge * ((2 + γ) / (1 + γ)) := by
      have h2γ_nn : 0 ≤ (2 + γ) / (1 + γ) := div_nonneg (by linarith) h1γ_pos.le
      have hagw_nn : 0 ≤ alphaGW / 6 := div_nonneg alphaGW_nonneg (by norm_num)
      rcases le_or_gt γ 0 with hγ_le0 | hγ_pos
      · have hmax0 : max γ 0 = 0 := max_eq_right hγ_le0
        rw [hmax0] at hc_ge
        have hfrac_ge : (2 : ℝ) ≤ (2 + γ) / (1 + γ) := by rw [le_div_iff₀ h1γ_pos]; linarith
        have h0bound := final_min 0 ⟨le_rfl, zero_le_one⟩
        calc (0.562 : ℝ)
            ≤ alphaGW / 6 *
                (1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * 0)) *
                  Real.exp (-alpha0 * (1 - 0)) + Real.exp (-2 * alpha0 * (1 - 0))) *
                ((2 + 0) / (1 + 0)) := h0bound
          _ = alphaGW / 6 *
                (1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * 0)) *
                  Real.exp (-alpha0 * (1 - 0)) + Real.exp (-2 * alpha0 * (1 - 0))) * 2 := by norm_num
          _ ≤ alphaGW / 6 * c_edge * 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_ge hagw_nn) (by norm_num)
          _ ≤ alphaGW / 6 * c_edge * ((2 + γ) / (1 + γ)) :=
              mul_le_mul_of_nonneg_left hfrac_ge (mul_nonneg hagw_nn hc_nn)
      · have hmaxγ : max γ 0 = γ := max_eq_left hγ_pos.le
        rw [hmaxγ] at hc_ge
        calc (0.562 : ℝ)
            ≤ alphaGW / 6 *
                (1 + 2 * Real.sqrt (1 - Real.exp (-2 * alpha0 * γ)) *
                  Real.exp (-alpha0 * (1 - γ)) + Real.exp (-2 * alpha0 * (1 - γ))) *
                ((2 + γ) / (1 + γ)) := final_min γ ⟨hγ_pos.le, hγ_hi⟩
          _ ≤ alphaGW / 6 * c_edge * ((2 + γ) / (1 + γ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_ge hagw_nn) h2γ_nn
    have hscale :
        (0.562 : ℝ) * ((1 + γ) / 2) ≤ alphaGW / 3 * (2 + γ) * (c_edge / 4) := by
      have hmul := mul_le_mul_of_nonneg_right hratio (show 0 ≤ (1 + γ) / 2 by linarith)
      have hEq :
          (alphaGW / 6) * c_edge * ((2 + γ) / (1 + γ)) * ((1 + γ) / 2) =
            alphaGW / 3 * (2 + γ) * (c_edge / 4) := by
        have hne : 1 + γ ≠ 0 := h1γ_pos.ne'
        field_simp; ring
      rwa [hEq] at hmul
    exact hscale.trans hprob_step

private lemma energy_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → Fin n → ℝ) (ψ : State n) :
    energy G w ψ =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ G.Adj i j then w i j * (star ψ ⬝ᵥ (hEdge i j *ᵥ ψ)).re else 0 := by
  unfold energy hamiltonian
  simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  · simp

end QMaxCutSDPPortExp

open QMaxCutSDP.Rounding

theorem solution {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (v : SDPVec n N) (hv : IsSFeasible v) :
    (∀ a : Fin 3, Integrable
      (fun r => energy G w (outState G (bits v a r) (thetaE v))) (QMaxCutSDP.Rounding.stdGaussian N)) ∧
    (0.562 : ℝ) * sObj G w v ≤ expectedEnergy G w v := by
  refine ⟨fun a => QMaxCutSDPPortExp.integrable_comp_bits v a fun z =>
      energy G w (outState G z (thetaE v)), ?_⟩
  have hexp : expectedEnergy G w v =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ G.Adj i j then
          w i j * ((1 / 3 : ℝ) * ∑ a : Fin 3,
            ∫ r, (star (outState G (bits v a r) (thetaE v)) ⬝ᵥ
              (hEdge i j *ᵥ outState G (bits v a r) (thetaE v))).re
              ∂QMaxCutSDP.Rounding.stdGaussian N)
        else 0 := by
    unfold expectedEnergy
    have ha_eq : ∀ a : Fin 3,
        ∫ r, energy G w (outState G (bits v a r) (thetaE v)) ∂QMaxCutSDP.Rounding.stdGaussian N =
          ∑ i : Fin n, ∑ j : Fin n,
            if i < j ∧ G.Adj i j then
              w i j * ∫ r, (star (outState G (bits v a r) (thetaE v)) ⬝ᵥ
                (hEdge i j *ᵥ outState G (bits v a r) (thetaE v))).re
                ∂QMaxCutSDP.Rounding.stdGaussian N
            else 0 := by
      intro a
      simp_rw [QMaxCutSDPPortExp.energy_eq_sum]
      rw [integral_finsetSum _ fun i _ =>
        QMaxCutSDPPortExp.integrable_comp_bits v a fun z =>
          ∑ j : Fin n, if i < j ∧ G.Adj i j then
            w i j * (star (outState G z (thetaE v)) ⬝ᵥ (hEdge i j *ᵥ outState G z (thetaE v))).re
          else 0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ =>
        QMaxCutSDPPortExp.integrable_comp_bits v a fun z =>
          if i < j ∧ G.Adj i j then
            w i j * (star (outState G z (thetaE v)) ⬝ᵥ (hEdge i j *ᵥ outState G z (thetaE v))).re
          else 0]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · exact integral_const_mul _ _
      · exact integral_zero _ _
    simp_rw [ha_eq]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [← Finset.mul_sum]; ring
    · simp
  rw [hexp]
  unfold sObj
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · have hstep := QMaxCutSDPPortExp.expected_edge_ge G v hv h.2
    calc (0.562 : ℝ) * ((1 / 4 : ℝ) * w i j * ((v.v0 - vEdge v i j) ⬝ᵥ v.v0))
        = w i j * ((0.562 : ℝ) * ((1 / 4 : ℝ) * ((v.v0 - vEdge v i j) ⬝ᵥ v.v0))) := by ring
      _ ≤ w i j * ((1 / 3 : ℝ) * ∑ a : Fin 3,
            ∫ r, (star (outState G (bits v a r) (thetaE v)) ⬝ᵥ
              (hEdge i j *ᵥ outState G (bits v a r) (thetaE v))).re
              ∂QMaxCutSDP.Rounding.stdGaussian N) := mul_le_mul_of_nonneg_left hstep (hw i j)
  · simp
