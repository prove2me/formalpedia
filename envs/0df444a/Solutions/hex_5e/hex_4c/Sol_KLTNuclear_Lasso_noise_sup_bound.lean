-- Prove2me | solution 1 for KLTNuclear.Lasso.noise_sup_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:20:09.734907+00:00
-- url     : https://prove2.me/submissions/5ff44c89-eb16-472f-84d5-0591730da8d2

import Mathlib
import Definitions.hex_91.hex_e1.Def_KLTNuclear_Lasso_Model
import Theorems.hex_a3.hex_27.Thm_KLTNuclear_Lasso_gaussian_tail

open MeasureTheory ProbabilityTheory

namespace KLTNuclearNoiseSup

open KLTNuclear.Lasso

/-- A weighted sum of independent `𝒩(0, σ²)` variables is `𝒩(0, σ² ∑ cᵢ²)`. -/
lemma map_wsum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} {ξ : Fin n → Ω → ℝ} {σ : ℝ} (hξ : IsGaussianNoise P ξ σ) (c : Fin n → ℝ)
    (s : Finset (Fin n)) :
    P.map (∑ i ∈ s, fun ω => c i * ξ i ω) =
      gaussianReal 0 (∑ i ∈ s, Real.toNNReal (c i ^ 2) * Real.toNNReal (σ ^ 2)) := by
  obtain ⟨hm, hind, hlaw⟩ := hξ
  have hY : iIndepFun (fun i => fun ω => c i * ξ i ω) P :=
    hind.comp (fun i y => c i * y) (fun i => by fun_prop)
  have hYm : ∀ i, Measurable (fun ω => c i * ξ i ω) := fun i => (hm i).const_mul _
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have : (0 : Ω → ℝ) = fun _ => (0 : ℝ) := rfl
    rw [this, Measure.map_const]
    simp [gaussianReal_zero_var]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (_ * _), add_comm (fun ω => _)]
    have hi := hY.indepFun_finsetSum_of_notMem hYm ha
    have ha' : P.map (fun ω => c a * ξ a ω) =
        gaussianReal 0 (Real.toNNReal (c a ^ 2) * Real.toNNReal (σ ^ 2)) := by
      have h1 : (fun ω => c a * ξ a ω) = (fun y => c a * y) ∘ ξ a := rfl
      rw [h1, ← Measure.map_map (by fun_prop) (hm a), hlaw a, gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp [Real.coe_toNNReal _ (sq_nonneg _)]
    have := gaussianReal_add_gaussianReal_of_indepFun hi ih ha'
    simpa using this

/-- The tail of `𝒩(0, v)` with `v ≤ σ²/n` beyond `t = bσ√(2 log p/n)`. -/
lemma tail_le {n p : ℕ} (hn : 0 < n) (hp : 2 ≤ p) {σ b : ℝ} (hσ : 0 < σ) (hb : 1 ≤ b)
    (v : NNReal) (hv : (v : ℝ) ≤ σ ^ 2 / n) :
    gaussianReal 0 v {y : ℝ | b * σ * Real.sqrt (2 * Real.log p / n) < |y|} ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) *
        Real.exp (-((b * Real.sqrt (2 * Real.log p)) ^ 2) / 2) / (b * Real.sqrt (2 * Real.log p))) := by
  set z := b * Real.sqrt (2 * Real.log p) with hz
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hlog : 0 < Real.log p := Real.log_pos hp1
  have hzpos : 0 < z := mul_pos (by linarith) (Real.sqrt_pos.2 (by positivity))
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hgv : gaussianReal 0 v = (gaussianReal 0 1).map (fun y => Real.sqrt v * y) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  rw [hgv, Measure.map_apply (by fun_prop) (measurableSet_lt measurable_const (by fun_prop))]
  refine le_trans (measure_mono ?_) (gaussian_tail hzpos)
  intro y hy
  simp only [Set.mem_preimage, Set.mem_setOf_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hy ⊢
  -- t = z · σ/√n ≥ z · √v
  have ht : b * σ * Real.sqrt (2 * Real.log p / n) = z * (σ / Real.sqrt n) := by
    rw [hz, Real.sqrt_div (by positivity)]; ring
  have hsv : Real.sqrt v ≤ σ / Real.sqrt n := by
    rw [show σ / Real.sqrt n = Real.sqrt (σ ^ 2 / n) by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hσ.le]]
    exact Real.sqrt_le_sqrt hv
  rw [ht] at hy
  by_contra hc
  push_neg at hc
  have : Real.sqrt v * |y| ≤ z * (σ / Real.sqrt n) :=
    mul_le_mul hsv hc (abs_nonneg _) (by positivity) |>.trans_eq (mul_comm _ _)
  linarith

lemma final_ineq {p : ℕ} (hp : 2 ≤ p) {b : ℝ} (hb : 1 ≤ b) :
    (p : ℝ) * (Real.sqrt (2 / Real.pi) *
        Real.exp (-((b * Real.sqrt (2 * Real.log p)) ^ 2) / 2) / (b * Real.sqrt (2 * Real.log p))) ≤
      1 / ((p : ℝ) ^ (b ^ 2 - 1) * Real.sqrt (Real.pi * Real.log p)) := by
  have hp0 : (0 : ℝ) < p := by positivity
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hlog : 0 < Real.log p := Real.log_pos hp1
  have hexp : Real.exp (-((b * Real.sqrt (2 * Real.log p)) ^ 2) / 2) = (p : ℝ) ^ (-(b ^ 2)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.rpow_def_of_pos hp0]
    congr 1; ring
  have hsq : Real.sqrt (2 / Real.pi) / Real.sqrt (2 * Real.log p) =
      1 / Real.sqrt (Real.pi * Real.log p) := by
    rw [div_eq_div_iff (Real.sqrt_pos.2 (by positivity)).ne' (Real.sqrt_pos.2 (by positivity)).ne',
      one_mul, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  have hpp : (p : ℝ) * (p : ℝ) ^ (-(b ^ 2)) = 1 / (p : ℝ) ^ (b ^ 2 - 1) := by
    rw [one_div, ← Real.rpow_neg hp0.le, neg_sub, Real.rpow_sub hp0, Real.rpow_one,
      Real.rpow_neg hp0.le]
    field_simp
  have hS : 0 < Real.sqrt (Real.pi * Real.log p) := Real.sqrt_pos.2 (by positivity)
  have hP : 0 < (p : ℝ) ^ (b ^ 2 - 1) := Real.rpow_pos_of_pos hp0 _
  have hb0 : 0 < b := by linarith
  calc (p : ℝ) * (Real.sqrt (2 / Real.pi) *
        Real.exp (-((b * Real.sqrt (2 * Real.log p)) ^ 2) / 2) / (b * Real.sqrt (2 * Real.log p)))
      = ((p : ℝ) * (p : ℝ) ^ (-(b ^ 2))) *
          (Real.sqrt (2 / Real.pi) / Real.sqrt (2 * Real.log p)) / b := by
        rw [hexp]; field_simp
    _ = 1 / ((p : ℝ) ^ (b ^ 2 - 1) * Real.sqrt (Real.pi * Real.log p)) / b := by
        rw [hpp, hsq]; field_simp
    _ ≤ 1 / ((p : ℝ) ^ (b ^ 2 - 1) * Real.sqrt (Real.pi * Real.log p)) :=
        div_le_self (by positivity) hb

end KLTNuclearNoiseSup

open KLTNuclear.Lasso KLTNuclearNoiseSup in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n p : ℕ} (hn : 0 < n) (hp : 2 ≤ p) (x : Fin n → Fin p → ℝ) (hx : GramDiagLeOne x)
    {σ : ℝ} (hσ : 0 < σ) {ξ : Fin n → Ω → ℝ} (hξ : IsGaussianNoise P ξ σ)
    {b : ℝ} (hb : 1 ≤ b) :
    P {ω | ¬ ∀ j : Fin p,
        |noiseVec x (fun i => ξ i ω) j| ≤ b * σ * Real.sqrt (2 * Real.log p / n)} ≤
      ENNReal.ofReal (1 / ((p : ℝ) ^ (b ^ 2 - 1) * Real.sqrt (Real.pi * Real.log p))) := by
  set t := b * σ * Real.sqrt (2 * Real.log p / n)
  set B := Real.sqrt (2 / Real.pi) *
    Real.exp (-((b * Real.sqrt (2 * Real.log p)) ^ 2) / 2) / (b * Real.sqrt (2 * Real.log p))
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hj : ∀ j : Fin p, P {ω | t < |noiseVec x (fun i => ξ i ω) j|} ≤ ENNReal.ofReal B := by
    intro j
    set c : Fin n → ℝ := fun i => x i j / n
    have hfun : (fun ω => noiseVec x (fun i => ξ i ω) j) = ∑ i, fun ω => c i * ξ i ω := by
      funext ω
      simp only [noiseVec, Finset.sum_apply, c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hmeas : Measurable (fun ω => noiseVec x (fun i => ξ i ω) j) := by
      have := hξ.1; simp only [noiseVec]; fun_prop
    have hlaw := map_wsum P hξ c Finset.univ
    rw [← hfun] at hlaw
    have hset : {ω | t < |noiseVec x (fun i => ξ i ω) j|} =
        (fun ω => noiseVec x (fun i => ξ i ω) j) ⁻¹' {y | t < |y|} := rfl
    rw [hset, ← Measure.map_apply hmeas (measurableSet_lt measurable_const (by fun_prop)), hlaw]
    refine tail_le hn hp hσ hb _ ?_
    have hg := hx j
    push_cast
    rw [← Finset.sum_mul]
    simp only [Real.coe_toNNReal _ (sq_nonneg _)]
    have : ∑ i, c i ^ 2 = (1 / (n : ℝ)) * ∑ i, x i j ^ 2 / n := by
      simp only [c, div_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [this]
    have h2 : ∑ i, x i j ^ 2 / (n : ℝ) ≤ 1 := by rw [← Finset.sum_div]; simpa [div_eq_inv_mul] using hg
    calc ((1 / (n : ℝ)) * ∑ i, x i j ^ 2 / n) * σ ^ 2 ≤ (1 / n * 1) * σ ^ 2 := by
          gcongr
      _ = σ ^ 2 / n := by ring
  have hsub : {ω | ¬ ∀ j : Fin p, |noiseVec x (fun i => ξ i ω) j| ≤ t} ⊆
      ⋃ j, {ω | t < |noiseVec x (fun i => ξ i ω) j|} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, not_forall, not_le] at hω
    simpa using hω
  calc P {ω | ¬ ∀ j : Fin p, |noiseVec x (fun i => ξ i ω) j| ≤ t}
      ≤ ∑ j, P {ω | t < |noiseVec x (fun i => ξ i ω) j|} :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _j : Fin p, ENNReal.ofReal B := Finset.sum_le_sum fun j _ => hj j
    _ = ENNReal.ofReal (p * B) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (final_ineq hp hb)
