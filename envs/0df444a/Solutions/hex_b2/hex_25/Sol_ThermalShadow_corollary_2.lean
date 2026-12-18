-- Prove2me | solution 1 for ThermalShadow.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:26:05.949103+00:00
-- url     : https://prove2.me/submissions/7fa0c117-bcfb-4d6e-b2e4-3e7d6a7f5530

import Mathlib
import Definitions.hex_b4.hex_1a.Def_ThermalShadow_PastSigma

open MeasureTheory

namespace L4T

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- the past σ-algebras are sub-σ-algebras -/
lemma past_le (X : ℕ → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (j : ℕ) :
    ThermalShadow.pastSigma X j ≤ mΩ := by
  apply iSup₂_le
  intro i _
  exact (hXm i).comap_le

lemma past_mono (X : ℕ → Ω → ℝ) {j j' : ℕ} (h : j ≤ j') :
    ThermalShadow.pastSigma X j ≤ ThermalShadow.pastSigma X j' := by
  apply iSup₂_le
  intro i hi
  exact le_iSup₂ (f := fun (i : ℕ) (_ : i < j') => MeasurableSpace.comap (X i) (borel ℝ)) i
    (lt_of_lt_of_le hi h)

lemma meas_past (X : ℕ → Ω → ℝ) {i j : ℕ} (h : i < j) :
    Measurable[ThermalShadow.pastSigma X j] (X i) := by
  rw [measurable_iff_comap_le]
  exact le_iSup₂ (f := fun (i : ℕ) (_ : i < j) => MeasurableSpace.comap (X i) (borel ℝ)) i h

/-- the indicator of `X i ≠ 0` -/
noncomputable def Bi (X : ℕ → Ω → ℝ) (i : ℕ) : Ω → ℝ := fun ω => if X i ω ≠ 0 then 1 else 0

lemma meas_ind : Measurable (fun x : ℝ => if x ≠ 0 then (1 : ℝ) else 0) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_singleton (0 : ℝ)).compl

lemma Bi_meas_past (X : ℕ → Ω → ℝ) {i j : ℕ} (h : i < j) :
    StronglyMeasurable[ThermalShadow.pastSigma X j] (Bi X i) :=
  (meas_ind.comp (meas_past X h)).stronglyMeasurable

lemma Bi_meas (X : ℕ → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (i : ℕ) : Measurable (Bi X i) :=
  meas_ind.comp (hXm i)

lemma Bi_nonneg (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : 0 ≤ Bi X i ω := by
  unfold Bi; split_ifs <;> norm_num

lemma Bi_le_one (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : Bi X i ω ≤ 1 := by
  unfold Bi; split_ifs <;> norm_num

lemma Bi_int (X : ℕ → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (i : ℕ) : Integrable (Bi X i) μ := by
  apply Integrable.of_bound (Bi_meas X hXm i).aestronglyMeasurable 1
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Bi_nonneg X i ω)]
  exact Bi_le_one X i ω

/-- the key conditional step: `∫ f · Bⱼ ≤ π ∫ f` for a nonnegative bounded past-measurable `f` -/
lemma key_cond (X : ℕ → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (j : ℕ) (π : ℝ)
    (hπ : μ[Bi X j | ThermalShadow.pastSigma X j] ≤ᵐ[μ] fun _ => π)
    (f : Ω → ℝ) (hf : StronglyMeasurable[ThermalShadow.pastSigma X j] f) (hf0 : ∀ ω, 0 ≤ f ω)
    (c : ℝ) (hfc : ∀ ω, f ω ≤ c) :
    ∫ ω, f ω * Bi X j ω ∂μ ≤ π * ∫ ω, f ω ∂μ := by
  have hle := past_le X hXm j
  have hfm : Measurable f := (hf.mono hle).measurable
  have hfint : Integrable f μ := by
    apply Integrable.of_bound hfm.aestronglyMeasurable c
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]
    exact hfc ω
  have hbound : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ c := by
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]
    exact hfc ω
  have h1 : ∫ ω, f ω * Bi X j ω ∂μ = ∫ ω, (μ[f * Bi X j | ThermalShadow.pastSigma X j]) ω ∂μ :=
    (integral_condExp hle).symm
  have h2 : μ[f * Bi X j | ThermalShadow.pastSigma X j] =ᵐ[μ]
      f * μ[Bi X j | ThermalShadow.pastSigma X j] :=
    condExp_stronglyMeasurable_mul_of_bound hle hf (Bi_int μ X hXm j) c hbound
  rw [h1, integral_congr_ae h2]
  have hint2 : Integrable (f * μ[Bi X j | ThermalShadow.pastSigma X j]) μ := by
    exact Integrable.bdd_mul (c := c) integrable_condExp hfm.aestronglyMeasurable hbound
  calc ∫ ω, (f * μ[Bi X j | ThermalShadow.pastSigma X j]) ω ∂μ
      ≤ ∫ ω, f ω * π ∂μ := by
        apply integral_mono_ae hint2 (hfint.mul_const π)
        filter_upwards [hπ] with ω hω
        simp only [Pi.mul_apply]
        exact mul_le_mul_of_nonneg_left hω (hf0 ω)
    _ = π * ∫ ω, f ω ∂μ := by rw [integral_mul_const, mul_comm]

lemma X_sq (w : ℝ) (hw0 : 0 < w) (X : ℕ → Ω → ℝ)
    (hXv : ∀ i ω, X i ω = -1 / w ∨ X i ω = 0 ∨ X i ω = 1 / w) (i : ℕ) (ω : Ω) :
    X i ω * X i ω = Bi X i ω / w ^ 2 := by
  unfold Bi
  rcases hXv i ω with h | h | h <;> rw [h]
  · have : -1 / w ≠ 0 := div_ne_zero (by norm_num) hw0.ne'
    rw [if_pos this]; field_simp
  · simp
  · have : 1 / w ≠ 0 := by positivity
    rw [if_pos this]; field_simp

lemma X_abs (w : ℝ) (hw0 : 0 < w) (X : ℕ → Ω → ℝ)
    (hXv : ∀ i ω, X i ω = -1 / w ∨ X i ω = 0 ∨ X i ω = 1 / w) (i : ℕ) (ω : Ω) :
    |X i ω| = Bi X i ω / w := by
  unfold Bi
  rcases hXv i ω with h | h | h <;> rw [h]
  · have : -1 / w ≠ 0 := div_ne_zero (by norm_num) hw0.ne'
    rw [if_pos this, abs_div, abs_neg, abs_one, abs_of_pos hw0]
  · simp
  · have : 1 / w ≠ 0 := by positivity
    rw [if_pos this, abs_div, abs_one, abs_of_pos hw0]

lemma XX_le (w : ℝ) (hw0 : 0 < w) (X : ℕ → Ω → ℝ)
    (hXv : ∀ i ω, X i ω = -1 / w ∨ X i ω = 0 ∨ X i ω = 1 / w) (i j : ℕ) (ω : Ω) :
    X i ω * X j ω ≤ Bi X i ω * Bi X j ω / w ^ 2 := by
  calc X i ω * X j ω ≤ |X i ω * X j ω| := le_abs_self _
    _ = |X i ω| * |X j ω| := abs_mul _ _
    _ = Bi X i ω * Bi X j ω / w ^ 2 := by
        rw [X_abs w hw0 X hXv, X_abs w hw0 X hXv]; field_simp

lemma binom_step (π : ℝ) (φ : ℕ → ℝ) (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * π ^ j * (1 - π) ^ (K - j) *
        ((1 - π) * φ j + π * φ (j + 1)) =
      ∑ j ∈ Finset.range (K + 2), ((K + 1).choose j : ℝ) * π ^ j * (1 - π) ^ (K + 1 - j) * φ j := by
  -- split the left side
  have hL : ∀ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * π ^ j * (1 - π) ^ (K - j) *
      ((1 - π) * φ j + π * φ (j + 1)) =
      (K.choose j : ℝ) * π ^ j * (1 - π) ^ (K + 1 - j) * φ j +
        (K.choose j : ℝ) * π ^ (j + 1) * (1 - π) ^ (K + 1 - (j + 1)) * φ (j + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e1 : K + 1 - j = (K - j) + 1 := by omega
    have e2 : K + 1 - (j + 1) = K - j := by omega
    rw [e1, e2, pow_succ, pow_succ]
    ring
  rw [Finset.sum_congr rfl hL, Finset.sum_add_distrib]
  -- peel the right side
  rw [Finset.sum_range_succ' (fun j => ((K + 1).choose j : ℝ) * π ^ j * (1 - π) ^ (K + 1 - j) * φ j)]
  have hpas : ∀ j ∈ Finset.range (K + 1), ((K + 1).choose (j + 1) : ℝ) * π ^ (j + 1) *
      (1 - π) ^ (K + 1 - (j + 1)) * φ (j + 1) =
      (K.choose j : ℝ) * π ^ (j + 1) * (1 - π) ^ (K + 1 - (j + 1)) * φ (j + 1) +
        (K.choose (j + 1) : ℝ) * π ^ (j + 1) * (1 - π) ^ (K + 1 - (j + 1)) * φ (j + 1) := by
    intro j _
    rw [Nat.choose_succ_succ']
    push_cast
    ring
  rw [Finset.sum_congr rfl hpas, Finset.sum_add_distrib]
  have htail : ∑ j ∈ Finset.range (K + 1), (K.choose (j + 1) : ℝ) * π ^ (j + 1) *
      (1 - π) ^ (K + 1 - (j + 1)) * φ (j + 1) +
      ((K + 1).choose 0 : ℝ) * π ^ 0 * (1 - π) ^ (K + 1 - 0) * φ 0 =
      ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * π ^ j * (1 - π) ^ (K + 1 - j) * φ j := by
    have h1 := Finset.sum_range_succ' (fun j => (K.choose j : ℝ) * π ^ j * (1 - π) ^ (K + 1 - j) * φ j)
      (K + 1)
    have h2 := Finset.sum_range_succ (fun j => (K.choose j : ℝ) * π ^ j * (1 - π) ^ (K + 1 - j) * φ j)
      (K + 1)
    simp only [Nat.choose_zero_right, Nat.choose_succ_self, Nat.cast_zero, zero_mul,
      add_zero] at h1 h2
    simp only [Nat.choose_zero_right]
    rw [← h1, h2]
  rw [add_assoc, htail]
  ring

/-- number of nonzero entries among the first `K` -/
noncomputable def Ncount (X : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range K).filter (fun i => X i ω ≠ 0)).card

lemma Ncount_succ (X : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) :
    Ncount X (K + 1) ω = Ncount X K ω + (if X K ω ≠ 0 then 1 else 0) := by
  unfold Ncount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

lemma Ncount_le (X : ℕ → Ω → ℝ) (K : ℕ) (ω : Ω) : Ncount X K ω ≤ K := by
  unfold Ncount
  calc _ ≤ (Finset.range K).card := Finset.card_filter_le _ _
    _ = K := Finset.card_range K

lemma Ncount_meas (X : ℕ → Ω → ℝ) (K : ℕ) :
    Measurable[ThermalShadow.pastSigma X K] (Ncount X K) := by
  induction K with
  | zero =>
    have : Ncount X 0 = fun _ => 0 := by funext ω; simp [Ncount]
    rw [this]; exact measurable_const
  | succ K ih =>
    have hfun : Ncount X (K + 1) = fun ω => Ncount X K ω + (if X K ω ≠ 0 then 1 else 0) := by
      funext ω; exact Ncount_succ X K ω
    rw [hfun]
    have h1 : Measurable[ThermalShadow.pastSigma X (K + 1)] (Ncount X K) :=
      ih.mono (past_mono X (Nat.le_succ K)) le_rfl
    have h2 : Measurable[ThermalShadow.pastSigma X (K + 1)]
        (fun ω => if X K ω ≠ 0 then (1 : ℕ) else 0) := by
      apply Measurable.ite _ measurable_const measurable_const
      exact (meas_past X (Nat.lt_succ_self K)) (measurableSet_singleton (0 : ℝ)).compl
    exact h1.add h2

lemma int_comp_N (X : ℕ → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (K : ℕ) (ψ : ℕ → ℝ) :
    Integrable (fun ω => ψ (Ncount X K ω)) μ := by
  have hNm : Measurable (Ncount X K) := (Ncount_meas X K).mono (past_le X hXm K) le_rfl
  apply Integrable.of_bound (((measurable_from_nat (f := ψ)).comp hNm).aestronglyMeasurable)
    (∑ j ∈ Finset.range (K + 1), |ψ j|)
  apply ae_of_all
  intro ω
  show ‖ψ (Ncount X K ω)‖ ≤ _
  rw [Real.norm_eq_abs]
  apply Finset.single_le_sum (f := fun j => |ψ j|) (fun j _ => abs_nonneg _)
  rw [Finset.mem_range]
  exact Nat.lt_succ_of_le (Ncount_le X K ω)

lemma domination (X : ℕ → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (π : ℝ) (hπ0 : 0 ≤ π)
    (hπ1 : π ≤ 1) (hπc : ∀ i, μ[Bi X i | ThermalShadow.pastSigma X i] ≤ᵐ[μ] fun _ => π) :
    ∀ K (φ : ℕ → ℝ), Monotone φ →
      ∫ ω, φ (Ncount X K ω) ∂μ ≤
        ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * π ^ j * (1 - π) ^ (K - j) * φ j := by
  intro K
  induction K with
  | zero =>
    intro φ _
    have h0 : ∀ ω, Ncount X 0 ω = 0 := fun ω => by simp [Ncount]
    simp only [h0, integral_const]
    simp [Measure.real]
  | succ K ih =>
    intro φ hφ
    set Δ : ℕ → ℝ := fun j => φ (j + 1) - φ j with hΔ
    have hΔ0 : ∀ j, 0 ≤ Δ j := fun j => sub_nonneg.mpr (hφ (Nat.le_succ j))
    have hpt : ∀ ω, φ (Ncount X (K + 1) ω) =
        φ (Ncount X K ω) + Δ (Ncount X K ω) * Bi X K ω := by
      intro ω
      rw [Ncount_succ]
      unfold Bi
      by_cases h : X K ω ≠ 0
      · simp only [h, if_true, ne_eq, not_false_eq_true, mul_one, hΔ]
        ring
      · simp only [h, if_false, add_zero, mul_zero]
    have hNmK : Measurable[ThermalShadow.pastSigma X K] (Ncount X K) := Ncount_meas X K
    have hcB : ∫ ω, Δ (Ncount X K ω) * Bi X K ω ∂μ ≤ π * ∫ ω, Δ (Ncount X K ω) ∂μ := by
      apply key_cond μ X hXm K π (hπc K) (fun ω => Δ (Ncount X K ω))
        (((measurable_from_nat (f := Δ)).comp hNmK).stronglyMeasurable) (fun ω => hΔ0 _)
        (∑ j ∈ Finset.range (K + 1), Δ j)
      intro ω
      apply Finset.single_le_sum (f := Δ) (fun j _ => hΔ0 j)
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Ncount_le X K ω)
    have hintΔB : Integrable (fun ω => Δ (Ncount X K ω) * Bi X K ω) μ := by
      apply Integrable.bdd_mul (c := ∑ j ∈ Finset.range (K + 1), |Δ j|) (Bi_int μ X hXm K)
      · exact ((measurable_from_nat (f := Δ)).comp
          ((Ncount_meas X K).mono (past_le X hXm K) le_rfl)).aestronglyMeasurable
      · apply ae_of_all
        intro ω
        rw [Real.norm_eq_abs]
        apply Finset.single_le_sum (f := fun j => |Δ j|) (fun j _ => abs_nonneg _)
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Ncount_le X K ω)
    set ψ : ℕ → ℝ := fun j => (1 - π) * φ j + π * φ (j + 1) with hψ
    have hψmono : Monotone ψ := by
      intro a b hab
      simp only [hψ]
      have h1 := hφ hab
      have h2 := hφ (Nat.succ_le_succ hab)
      have h3 : 0 ≤ 1 - π := by linarith
      nlinarith
    calc ∫ ω, φ (Ncount X (K + 1) ω) ∂μ
        = ∫ ω, φ (Ncount X K ω) ∂μ + ∫ ω, Δ (Ncount X K ω) * Bi X K ω ∂μ := by
          simp only [hpt]
          rw [integral_add (int_comp_N μ X hXm K φ) hintΔB]
      _ ≤ ∫ ω, φ (Ncount X K ω) ∂μ + π * ∫ ω, Δ (Ncount X K ω) ∂μ := by linarith
      _ = ∫ ω, ψ (Ncount X K ω) ∂μ := by
          rw [← integral_const_mul, ← integral_add (int_comp_N μ X hXm K φ)
            ((int_comp_N μ X hXm K Δ).const_mul π)]
          congr 1
          funext ω
          simp only [hψ, hΔ]
          ring
      _ ≤ ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * π ^ j * (1 - π) ^ (K - j) * ψ j :=
          ih ψ hψmono
      _ = _ := binom_step π φ K

end L4T

namespace C2T

/-- `e^x − 1 ≤ x + x²/2 + (2/9)x³` on `[0,1]` -/
lemma exp_sub_one_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x - 1 ≤ x + x ^ 2 / 2 + 2 / 9 * x ^ 3 := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, div_one, zero_add, Nat.succ_eq_add_one] at h
  rw [abs_of_nonneg h0] at h
  have h2 := (abs_le.mp h).2
  norm_num at h2
  nlinarith [h2]

/-- `e^z − 1 − z ≤ z²/2 + z³/6 + (5/96) z⁴` on `[0,1]` -/
lemma exp_sub_one_sub_le (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    Real.exp z - 1 - z ≤ z ^ 2 / 2 + z ^ 3 / 6 + 5 / 96 * z ^ 4 := by
  have h := Real.exp_bound (x := z) (by rw [abs_of_nonneg h0]; exact h1) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, div_one, zero_add, Nat.succ_eq_add_one] at h
  rw [abs_of_nonneg h0] at h
  have h2 := (abs_le.mp h).2
  norm_num at h2
  nlinarith [h2]

/-- monotonicity of `y ↦ e^y − 1 − y` on `[0, ∞)` -/
lemma g_mono (y y' : ℝ) (h0 : 0 ≤ y) (h : y ≤ y') :
    Real.exp y - 1 - y ≤ Real.exp y' - 1 - y' := by
  have h1 : Real.exp y * (1 + (y' - y)) ≤ Real.exp y' := by
    have := Real.add_one_le_exp (y' - y)
    calc Real.exp y * (1 + (y' - y)) ≤ Real.exp y * Real.exp (y' - y) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos y).le
      _ = Real.exp y' := by rw [← Real.exp_add]; ring_nf
  have h2 : 1 ≤ Real.exp y := Real.one_le_exp h0
  nlinarith

lemma s0_bounds : (2 / Real.sqrt 3) ^ 2 = 4 / 3 ∧ 2 / Real.sqrt 3 ≤ 1.15475 ∧ 0 < 2 / Real.sqrt 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, by positivity⟩
  · rw [div_pow, h3]; norm_num
  · rw [div_le_iff₀ hpos]
    nlinarith [h3, hpos]

lemma poly_ineq (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 0.205) :
    2 / 3 * (lam + lam ^ 2 / 4 + lam ^ 3 / 18) ^ 2 + 1.5397 / 6 * (1.171 * lam ^ 3) +
      5 / 96 * (16 / 9) * (1.233 * lam ^ 4) + 1.15475 * (lam ^ 2 / 4 + lam ^ 3 / 18) ≤
      1.95 * lam ^ 2 / (2 * (1 - lam)) := by
  have hlt : 0 < 2 * (1 - lam) := by norm_num at h1; linarith
  rw [le_div_iff₀ hlt]
  have hb : 0 ≤ 0.205 - lam := by linarith
  have hl2 : 0 ≤ lam ^ 2 := sq_nonneg lam
  -- divide out `lam²`: show the bracket is at most `1.95`
  have key : (2 / 3 * (1 + lam / 4 + lam ^ 2 / 18) ^ 2 + 1.5397 / 6 * (1.171 * lam) +
      5 / 96 * (16 / 9) * (1.233 * lam ^ 2) + 1.15475 * (1 / 4 + lam / 18)) * (2 * (1 - lam)) ≤ 1.95 := by
    nlinarith [mul_nonneg h0 hb, mul_nonneg (mul_nonneg h0 h0) hb, mul_nonneg (mul_nonneg h0 h0) h0,
      mul_nonneg (mul_nonneg (mul_nonneg h0 h0) h0) hb, mul_nonneg (mul_nonneg (mul_nonneg h0 h0) h0) h0]
  have expand : (2 / 3 * (lam + lam ^ 2 / 4 + lam ^ 3 / 18) ^ 2 + 1.5397 / 6 * (1.171 * lam ^ 3) +
      5 / 96 * (16 / 9) * (1.233 * lam ^ 4) + 1.15475 * (lam ^ 2 / 4 + lam ^ 3 / 18)) * (2 * (1 - lam)) =
      lam ^ 2 * ((2 / 3 * (1 + lam / 4 + lam ^ 2 / 18) ^ 2 + 1.5397 / 6 * (1.171 * lam) +
      5 / 96 * (16 / 9) * (1.233 * lam ^ 2) + 1.15475 * (1 / 4 + lam / 18)) * (2 * (1 - lam))) := by
    ring
  rw [expand]
  calc lam ^ 2 * ((2 / 3 * (1 + lam / 4 + lam ^ 2 / 18) ^ 2 + 1.5397 / 6 * (1.171 * lam) +
      5 / 96 * (16 / 9) * (1.233 * lam ^ 2) + 1.15475 * (1 / 4 + lam / 18)) * (2 * (1 - lam)))
      ≤ lam ^ 2 * 1.95 := mul_le_mul_of_nonneg_left key hl2
    _ = 1.95 * lam ^ 2 := by ring

/-- the analytic heart: the binomial-type log-mgf is at most `1.95 λ² / (2(1−λ))` -/
lemma analytic (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 0.205) (s a : ℝ) (hs0 : 0 ≤ s)
    (hs : s ≤ 2 / Real.sqrt 3) (ha0 : 0 < a) (ha : a ≤ 1 / 2) :
    Real.exp ((s / a) * (Real.exp (lam * a) - 1)) - 1 - lam * s ≤
      1.95 * lam ^ 2 / (2 * (1 - lam)) := by
  obtain ⟨hs0sq, hs0le, hs0pos⟩ := s0_bounds
  set s0 := 2 / Real.sqrt 3 with hs0def
  set c := lam + lam ^ 2 / 4 + lam ^ 3 / 18 with hc
  have hx0 : 0 ≤ lam * a := mul_nonneg h0 ha0.le
  have hx1 : lam * a ≤ 1 := by nlinarith
  -- step 1
  have hstep1 : (s / a) * (Real.exp (lam * a) - 1) ≤ s * c := by
    have he := exp_sub_one_le (lam * a) hx0 hx1
    have h2 : (s / a) * (Real.exp (lam * a) - 1) ≤ (s / a) * (lam * a + (lam * a) ^ 2 / 2 +
        2 / 9 * (lam * a) ^ 3) := mul_le_mul_of_nonneg_left he (div_nonneg hs0 ha0.le)
    have h3 : (s / a) * (lam * a + (lam * a) ^ 2 / 2 + 2 / 9 * (lam * a) ^ 3) =
        s * (lam + lam ^ 2 * a / 2 + 2 / 9 * lam ^ 3 * a ^ 2) := by
      field_simp
    have h4 : lam ^ 2 * a / 2 ≤ lam ^ 2 / 4 := by nlinarith [sq_nonneg lam]
    have h5 : 2 / 9 * lam ^ 3 * a ^ 2 ≤ lam ^ 3 / 18 := by
      have : a ^ 2 ≤ 1 / 4 := by nlinarith
      have hl3 : 0 ≤ lam ^ 3 := pow_nonneg h0 3
      nlinarith
    rw [h3] at h2
    have h6 : s * (lam + lam ^ 2 * a / 2 + 2 / 9 * lam ^ 3 * a ^ 2) ≤ s * c := by
      apply mul_le_mul_of_nonneg_left _ hs0
      rw [hc]; linarith
    linarith
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hclam : lam ≤ c := by rw [hc]; nlinarith [sq_nonneg lam, pow_nonneg h0 3]
  -- step 2: monotone in `s`
  have hstep2 : Real.exp ((s / a) * (Real.exp (lam * a) - 1)) - 1 - lam * s ≤
      (Real.exp (s0 * c) - 1 - s0 * c) + s0 * (c - lam) := by
    have e1 : Real.exp ((s / a) * (Real.exp (lam * a) - 1)) ≤ Real.exp (s * c) :=
      Real.exp_le_exp.mpr hstep1
    have e2 := g_mono (s * c) (s0 * c) (mul_nonneg hs0 hc0)
      (mul_le_mul_of_nonneg_right hs hc0)
    have e3 : s * (c - lam) ≤ s0 * (c - lam) :=
      mul_le_mul_of_nonneg_right hs (by linarith)
    nlinarith
  -- step 3: Taylor bound
  -- step 4: polynomial inequality
  have hl2le : lam ^ 2 ≤ 0.205 * lam := by nlinarith
  have hl3le : lam ^ 3 ≤ 0.042025 * lam := by
    have : lam ^ 3 = lam * lam ^ 2 := by ring
    have hl2' : lam ^ 2 ≤ 0.042025 := by nlinarith
    rw [this]; nlinarith
  have hd : c ≤ 1.0536 * lam := by rw [hc]; linarith
  have hc3 : c ^ 3 ≤ 1.171 * lam ^ 3 := by
    have h := pow_le_pow_left₀ hc0 hd 3
    rw [mul_pow] at h
    have hl3 : 0 ≤ lam ^ 3 := pow_nonneg h0 3
    have hn : (1.0536 : ℝ) ^ 3 ≤ 1.171 := by norm_num
    calc c ^ 3 ≤ 1.0536 ^ 3 * lam ^ 3 := h
      _ ≤ 1.171 * lam ^ 3 := mul_le_mul_of_nonneg_right hn hl3
  have hc4 : c ^ 4 ≤ 1.233 * lam ^ 4 := by
    have h := pow_le_pow_left₀ hc0 hd 4
    rw [mul_pow] at h
    have hl4 : 0 ≤ lam ^ 4 := pow_nonneg h0 4
    have hn : (1.0536 : ℝ) ^ 4 ≤ 1.233 := by norm_num
    calc c ^ 4 ≤ 1.0536 ^ 4 * lam ^ 4 := h
      _ ≤ 1.233 * lam ^ 4 := mul_le_mul_of_nonneg_right hn hl4
  have hz0 : 0 ≤ s0 * c := mul_nonneg hs0pos.le hc0
  have hz1 : s0 * c ≤ 1 := by
    have hc1 : c ≤ 0.216 := by norm_num at h1 ⊢; linarith
    have := mul_le_mul hs0le hc1 hc0 (by norm_num)
    norm_num at this ⊢
    linarith
  have hstep3 := exp_sub_one_sub_le (s0 * c) hz0 hz1
  have hs03 : s0 ^ 3 ≤ 1.5397 := by
    have : s0 ^ 3 = s0 ^ 2 * s0 := by ring
    rw [this, hs0sq]; nlinarith
  have hs04 : s0 ^ 4 = 16 / 9 := by
    have : s0 ^ 4 = (s0 ^ 2) ^ 2 := by ring
    rw [this, hs0sq]; norm_num
  have hbound : (Real.exp (s0 * c) - 1 - s0 * c) + s0 * (c - lam) ≤
      2 / 3 * c ^ 2 + 1.5397 / 6 * (1.171 * lam ^ 3) + 5 / 96 * (16 / 9) * (1.233 * lam ^ 4) +
        1.15475 * (lam ^ 2 / 4 + lam ^ 3 / 18) := by
    have t1 : (s0 * c) ^ 2 / 2 = 2 / 3 * c ^ 2 := by rw [mul_pow, hs0sq]; ring
    have t2 : (s0 * c) ^ 3 / 6 ≤ 1.5397 / 6 * (1.171 * lam ^ 3) := by
      rw [mul_pow]
      have := mul_le_mul hs03 hc3 (pow_nonneg hc0 3) (by norm_num)
      linarith
    have t3 : 5 / 96 * (s0 * c) ^ 4 ≤ 5 / 96 * (16 / 9) * (1.233 * lam ^ 4) := by
      rw [mul_pow, hs04]
      linarith only [hc4]
    have t4 : s0 * (c - lam) ≤ 1.15475 * (lam ^ 2 / 4 + lam ^ 3 / 18) := by
      have : c - lam = lam ^ 2 / 4 + lam ^ 3 / 18 := by rw [hc]; ring
      rw [this]
      apply mul_le_mul_of_nonneg_right hs0le
      positivity
    linarith only [hstep3, t1, t2, t3, t4]
  have hfinal : 2 / 3 * c ^ 2 + 1.5397 / 6 * (1.171 * lam ^ 3) + 5 / 96 * (16 / 9) * (1.233 * lam ^ 4) +
        1.15475 * (lam ^ 2 / 4 + lam ^ 3 / 18) ≤ 1.95 * lam ^ 2 / (2 * (1 - lam)) := by
    rw [hc]; exact poly_ineq lam h0 h1
  linarith only [hstep2, hbound, hfinal]

/-! ### Binomial sums -/

lemma binom_one (π : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) = 1 := by
  have h := (add_pow π (1 - π) k).symm
  rw [show π + (1 - π) = 1 by ring, one_pow] at h
  calc ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j)
      = ∑ m ∈ Finset.range (k + 1), π ^ m * (1 - π) ^ (k - m) * (k.choose m : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = 1 := h

lemma binom_exp (π x : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) * Real.exp (x * j) =
      (π * Real.exp x + (1 - π)) ^ k := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow, ← Real.exp_nat_mul]
  ring_nf

lemma binom_mean (π : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) * (j : ℝ) = k * π := by
  cases k with
  | zero => simp
  | succ K =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have h : ∀ i ∈ Finset.range (K + 1), ((K + 1).choose (i + 1) : ℝ) * π ^ (i + 1) *
        (1 - π) ^ (K + 1 - (i + 1)) * ((i + 1 : ℕ) : ℝ) =
        ((K + 1 : ℕ) : ℝ) * π * ((K.choose i : ℝ) * π ^ i * (1 - π) ^ (K - i)) := by
      intro i _
      have hc := Nat.add_one_mul_choose_eq K i
      have hcR : ((K + 1 : ℕ) : ℝ) * (K.choose i : ℝ) = ((K + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) := by
        exact_mod_cast hc
      rw [show K + 1 - (i + 1) = K - i by omega]
      calc ((K + 1).choose (i + 1) : ℝ) * π ^ (i + 1) * (1 - π) ^ (K - i) * ((i + 1 : ℕ) : ℝ)
          = (((K + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) * π ^ (i + 1) * (1 - π) ^ (K - i) := by
            ring
        _ = ((K + 1 : ℕ) : ℝ) * (K.choose i : ℝ) * π ^ (i + 1) * (1 - π) ^ (K - i) := by rw [hcR]
        _ = _ := by ring
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, binom_one]
    push_cast
    ring

lemma binom_psi (π lam a : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) *
        (Real.exp (lam * a * j) - 1 - lam * a * j) =
      (π * Real.exp (lam * a) + (1 - π)) ^ k - 1 - lam * a * (k * π) := by
  have e1 := binom_exp π (lam * a) k
  have e2 := binom_one π k
  have e3 := binom_mean π k
  have hsplit : ∀ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) *
      (Real.exp (lam * a * j) - 1 - lam * a * j) =
      (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) * Real.exp (lam * a * j) -
        (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) -
        lam * a * ((k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) * (j : ℝ)) := by
    intro j _; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    e1, e2, e3]

/-- `ψ(t) := eᵗ − 1 − t` is dominated by its value at `|t|` -/
lemma psi_abs (t : ℝ) : Real.exp t - 1 - t ≤ Real.exp |t| - 1 - |t| := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    have hs := Real.sinh_le_self_iff.mpr h.le
    rw [Real.sinh_eq] at hs
    linarith

open L4T in
/-- the per-block moment generating function bound -/
lemma block_mgf {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : ℝ) (hw0 : 0 < w) (X : ℕ → Ω → ℝ) (hXm : ∀ i, Measurable (X i))
    (hXv : ∀ i ω, X i ω = -1 / w ∨ X i ω = 0 ∨ X i ω = 1 / w)
    (hcond : ∀ i, μ[(fun ω => if X i ω ≠ 0 then (1 : ℝ) else 0) | ThermalShadow.pastSigma X i]
      ≤ᵐ[μ] fun _ => 2 / Real.sqrt 3 * w)
    (k : ℕ) (hk : 1 ≤ k) (hkw : 2 / w ≤ k) (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 0.205)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∫ ω, Real.exp (lam * (σ * ((∑ i ∈ Finset.range k, X i ω) / k -
        ∫ ω', (∑ i ∈ Finset.range k, X i ω') / k ∂μ))) ∂μ ≤
      Real.exp (1.95 * lam ^ 2 / (2 * (1 - lam))) := by
  set Y : Ω → ℝ := fun ω => (∑ i ∈ Finset.range k, X i ω) / k with hY
  set m := ∫ ω, Y ω ∂μ with hm
  set π := min 1 (2 / Real.sqrt 3 * w) with hπ
  have hπ0 : 0 ≤ π := le_min zero_le_one (by positivity)
  have hπ1 : π ≤ 1 := min_le_left _ _
  have hπw : π ≤ 2 / Real.sqrt 3 * w := min_le_right _ _
  have hπc : ∀ i, μ[Bi X i | ThermalShadow.pastSigma X i] ≤ᵐ[μ] fun _ => π := by
    intro i
    have h1 : μ[Bi X i | ThermalShadow.pastSigma X i] ≤ᵐ[μ] fun _ => 2 / Real.sqrt 3 * w :=
      hcond i
    have h2 : μ[Bi X i | ThermalShadow.pastSigma X i] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
      have hm := condExp_mono (m := ThermalShadow.pastSigma X i) (Bi_int μ X hXm i)
        (integrable_const (1 : ℝ)) (ae_of_all _ (Bi_le_one X i))
      rw [condExp_const (past_le X hXm i)] at hm
      exact hm
    filter_upwards [h1, h2] with ω h1 h2
    exact le_min h2 h1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkw' : 2 ≤ (k : ℝ) * w := by
    have := (div_le_iff₀ hw0).mp hkw
    linarith
  set a : ℝ := 1 / (k * w) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 2 := by
    rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- `|Y| ≤ a N`
  have hsumB : ∀ ω, ∑ i ∈ Finset.range k, Bi X i ω = (Ncount X k ω : ℝ) := by
    intro ω
    unfold Bi Ncount
    rw [Finset.sum_boole]
  have hYle : ∀ ω, |Y ω| ≤ a * Ncount X k ω := by
    intro ω
    simp only [hY]
    rw [abs_div, abs_of_pos hkpos]
    have h1 : |∑ i ∈ Finset.range k, X i ω| ≤ ∑ i ∈ Finset.range k, |X i ω| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ Finset.range k, |X i ω| = (Ncount X k ω : ℝ) / w := by
      simp only [X_abs w hw0 X hXv]
      rw [← Finset.sum_div, hsumB]
    rw [h2] at h1
    calc |∑ i ∈ Finset.range k, X i ω| / k ≤ (Ncount X k ω : ℝ) / w / k :=
          div_le_div_of_nonneg_right h1 hkpos.le
      _ = a * Ncount X k ω := by rw [ha]; field_simp
  have hYbd : ∀ ω, |Y ω| ≤ 1 / w := by
    intro ω
    refine le_trans (hYle ω) ?_
    have hN : (Ncount X k ω : ℝ) ≤ k := by exact_mod_cast Ncount_le X k ω
    calc a * Ncount X k ω ≤ a * k := mul_le_mul_of_nonneg_left hN ha0.le
      _ = 1 / w := by rw [ha]; field_simp
  have hYm : Measurable Y := (Finset.measurable_sum _ (fun i _ => hXm i)).div_const _
  have hσabs : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  -- integrability helpers
  have hint_exp : ∀ c : ℝ, Integrable (fun ω => Real.exp (c * Y ω)) μ := by
    intro c
    apply Integrable.of_bound ((hYm.const_mul c).exp).aestronglyMeasurable (Real.exp (|c| * (1 / w)))
    apply ae_of_all
    intro ω
    show ‖Real.exp (c * Y ω)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc c * Y ω ≤ |c * Y ω| := le_abs_self _
      _ = |c| * |Y ω| := abs_mul _ _
      _ ≤ |c| * (1 / w) := mul_le_mul_of_nonneg_left (hYbd ω) (abs_nonneg _)
  have hYint : Integrable Y μ := by
    apply Integrable.of_bound hYm.aestronglyMeasurable (1 / w)
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs]
    exact hYbd ω
  -- the pointwise bound
  set φ : ℕ → ℝ := fun j => Real.exp (lam * a * j) - 1 - lam * a * j with hφ
  have hφmono : Monotone φ := by
    intro i j hij
    apply g_mono
    · positivity
    · apply mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by positivity)
  have hpt : ∀ ω, Real.exp (lam * σ * Y ω) ≤ 1 + lam * σ * Y ω + φ (Ncount X k ω) := by
    intro ω
    have h1 := psi_abs (lam * σ * Y ω)
    have h2 : |lam * σ * Y ω| ≤ lam * a * (Ncount X k ω) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hl0, hσabs, mul_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hYle ω) hl0
    have h3 := g_mono |lam * σ * Y ω| (lam * a * (Ncount X k ω)) (abs_nonneg _) h2
    simp only [hφ]
    linarith
  have hφint := int_comp_N μ X hXm k φ
  -- integrate
  have hE : ∫ ω, Real.exp (lam * σ * Y ω) ∂μ ≤ 1 + lam * σ * m + ∫ ω, φ (Ncount X k ω) ∂μ := by
    have hi1 : Integrable (fun ω => 1 + lam * σ * Y ω) μ :=
      (integrable_const 1).add (hYint.const_mul (lam * σ))
    have hrhs : Integrable (fun ω => 1 + lam * σ * Y ω + φ (Ncount X k ω)) μ := hi1.add hφint
    have e1 : ∫ ω, (1 + lam * σ * Y ω + φ (Ncount X k ω)) ∂μ =
        ∫ ω, (1 + lam * σ * Y ω) ∂μ + ∫ ω, φ (Ncount X k ω) ∂μ :=
      integral_add (f := fun ω => 1 + lam * σ * Y ω) (g := fun ω => φ (Ncount X k ω)) hi1 hφint
    have e2 : ∫ ω, (1 + lam * σ * Y ω) ∂μ = 1 + lam * σ * m := by
      rw [integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => lam * σ * Y ω) (integrable_const 1)
        (hYint.const_mul (lam * σ)), integral_const, integral_const_mul]
      simp [Measure.real, hm]
    calc ∫ ω, Real.exp (lam * σ * Y ω) ∂μ ≤ ∫ ω, (1 + lam * σ * Y ω + φ (Ncount X k ω)) ∂μ :=
          integral_mono (hint_exp _) hrhs hpt
      _ = 1 + lam * σ * m + ∫ ω, φ (Ncount X k ω) ∂μ := by rw [e1, e2]
  -- binomial domination and the analytic estimate
  have hR : ∫ ω, φ (Ncount X k ω) ∂μ ≤ 1.95 * lam ^ 2 / (2 * (1 - lam)) := by
    have hdom := domination μ X hXm π hπ0 hπ1 hπc k φ hφmono
    rw [show (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * π ^ j * (1 - π) ^ (k - j) * φ j) =
      (π * Real.exp (lam * a) + (1 - π)) ^ k - 1 - lam * a * (k * π) from binom_psi π lam a k] at hdom
    set s := π / w with hs
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 2 / Real.sqrt 3 := by
      rw [hs, div_le_iff₀ hw0]; exact hπw
    have hkπ : (k : ℝ) * π = s / a := by
      rw [hs, ha]; field_simp
    have hpow : (π * Real.exp (lam * a) + (1 - π)) ^ k ≤
        Real.exp ((s / a) * (Real.exp (lam * a) - 1)) := by
      have hbase : π * Real.exp (lam * a) + (1 - π) = 1 + π * (Real.exp (lam * a) - 1) := by ring
      have hx : 0 ≤ π * (Real.exp (lam * a) - 1) := by
        apply mul_nonneg hπ0
        linarith [Real.one_le_exp (show 0 ≤ lam * a by positivity)]
      rw [hbase]
      calc (1 + π * (Real.exp (lam * a) - 1)) ^ k ≤ (Real.exp (π * (Real.exp (lam * a) - 1))) ^ k := by
            apply pow_le_pow_left₀ (by linarith)
            have := Real.add_one_le_exp (π * (Real.exp (lam * a) - 1))
            linarith
        _ = Real.exp ((s / a) * (Real.exp (lam * a) - 1)) := by
            rw [← Real.exp_nat_mul, ← hkπ]; ring_nf
    have hlin : lam * a * (k * π) = lam * s := by
      rw [hkπ]; field_simp
    have han := analytic lam hl0 hl1 s a hs0 hs1 ha0 ha1
    linarith
  -- assemble
  have hfac : ∀ ω, Real.exp (lam * (σ * (Y ω - m))) = Real.exp (-(lam * σ * m)) * Real.exp (lam * σ * Y ω) := by
    intro ω; rw [← Real.exp_add]; ring_nf
  show ∫ ω, Real.exp (lam * (σ * (Y ω - m))) ∂μ ≤ _
  simp only [hfac]
  rw [integral_const_mul]
  calc Real.exp (-(lam * σ * m)) * ∫ ω, Real.exp (lam * σ * Y ω) ∂μ
      ≤ Real.exp (-(lam * σ * m)) * (1 + lam * σ * m + ∫ ω, φ (Ncount X k ω) ∂μ) :=
        mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le
    _ ≤ Real.exp (-(lam * σ * m)) * Real.exp (lam * σ * m + ∫ ω, φ (Ncount X k ω) ∂μ) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have := Real.add_one_le_exp (lam * σ * m + ∫ ω, φ (Ncount X k ω) ∂μ)
        linarith
    _ = Real.exp (∫ ω, φ (Ncount X k ω) ∂μ) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (1.95 * lam ^ 2 / (2 * (1 - lam))) := Real.exp_le_exp.mpr hR

open ProbabilityTheory in
/-- Chernoff bound for a sum of independent centered block means -/
lemma tail {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℕ) (Y : Fin r → Ω → ℝ) (hYm : ∀ i, Measurable (Y i)) (C : ℝ)
    (hYbd : ∀ i ω, |Y i ω| ≤ C) (m : Fin r → ℝ) (hmC : ∀ i, |m i| ≤ C) (hind : iIndepFun Y μ)
    (σ : ℝ) (hσ : |σ| = 1) (lam : ℝ) (hl0 : 0 ≤ lam) (B : ℝ)
    (hmgf : ∀ i, ∫ ω, Real.exp (lam * (σ * (Y i ω - m i))) ∂μ ≤ Real.exp B) (t : ℝ) :
    μ.real {ω | t ≤ ∑ i, σ * (Y i ω - m i)} ≤ Real.exp (-lam * t) * Real.exp B ^ r := by
  set Zf : Fin r → Ω → ℝ := fun i => (fun x => σ * (x - m i)) ∘ Y i with hZf
  have hZind : iIndepFun Zf μ :=
    hind.comp (fun i x => σ * (x - m i)) (fun i => (measurable_id.sub_const _).const_mul _)
  have hZm : ∀ i, Measurable (Zf i) := fun i => ((hYm i).sub_const _).const_mul _
  have hsum : ∀ ω, (∑ i, Zf i) ω = ∑ i, σ * (Y i ω - m i) := by
    intro ω; rw [Finset.sum_apply]; rfl
  have hZbd : ∀ ω, |(∑ i, Zf i) ω| ≤ r * (2 * C) := by
    intro ω
    rw [hsum]
    calc |∑ i, σ * (Y i ω - m i)| ≤ ∑ i, |σ * (Y i ω - m i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin r, 2 * C := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, hσ, one_mul]
          calc |Y i ω - m i| ≤ |Y i ω| + |m i| := abs_sub _ _
            _ ≤ C + C := add_le_add (hYbd i ω) (hmC i)
            _ = 2 * C := by ring
      _ = r * (2 * C) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSm : Measurable (∑ i, Zf i) := by
    have h := Finset.measurable_sum (f := Zf) Finset.univ (fun i _ => hZm i)
    convert h using 1
    funext ω
    exact Finset.sum_apply ω _ _
  have hint : Integrable (fun ω => Real.exp (lam * (∑ i, Zf i) ω)) μ := by
    apply Integrable.of_bound ((hSm.const_mul lam).exp).aestronglyMeasurable
      (Real.exp (lam * (r * (2 * C))))
    apply ae_of_all
    intro ω
    show ‖Real.exp (lam * (∑ i, Zf i) ω)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc lam * (∑ i, Zf i) ω ≤ lam * |(∑ i, Zf i) ω| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hl0
      _ ≤ lam * (r * (2 * C)) := mul_le_mul_of_nonneg_left (hZbd ω) hl0
  have h := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i, Zf i) t hl0 hint
  rw [hZind.mgf_sum hZm] at h
  have hset : {ω | t ≤ (∑ i, Zf i) ω} = {ω | t ≤ ∑ i, σ * (Y i ω - m i)} := by
    ext ω; simp only [Set.mem_setOf_eq, hsum]
  rw [hset] at h
  refine le_trans h (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  calc ∏ i ∈ Finset.univ, mgf (Zf i) μ lam ≤ ∏ _i ∈ (Finset.univ : Finset (Fin r)), Real.exp B := by
        apply Finset.prod_le_prod (fun i _ => mgf_nonneg)
        intro i _
        exact hmgf i
    _ = Real.exp B ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

open L4T in
lemma Y_bound {Ω : Type*} [MeasurableSpace Ω] (w : ℝ) (hw0 : 0 < w) (X : ℕ → Ω → ℝ)
    (hXv : ∀ i ω, X i ω = -1 / w ∨ X i ω = 0 ∨ X i ω = 1 / w) (k : ℕ) (hk : 1 ≤ k) (ω : Ω) :
    |(∑ i ∈ Finset.range k, X i ω) / k| ≤ 1 / w := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [abs_div, abs_of_pos hkpos, div_le_iff₀ hkpos]
  calc |∑ i ∈ Finset.range k, X i ω| ≤ ∑ i ∈ Finset.range k, |X i ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range k, 1 / w := by
        apply Finset.sum_le_sum
        intro i _
        rw [X_abs w hw0 X hXv]
        exact div_le_div_of_nonneg_right (Bi_le_one X i ω) hw0.le
    _ = 1 / w * k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end C2T



open C2T in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (r : ℕ) (X : Fin r → ℕ → Ω → ℝ)
    (hXm : ∀ i j, Measurable (X i j))
    (hXv : ∀ i j ω, X i j ω = -1 / w ∨ X i j ω = 0 ∨ X i j ω = 1 / w)
    (hcond : ∀ i j, μ[(fun ω => if X i j ω ≠ 0 then (1 : ℝ) else 0) | ThermalShadow.pastSigma (X i) j]
      ≤ᵐ[μ] fun _ => 2 / Real.sqrt 3 * w)
    (k : ℕ) (hk : 1 ≤ k) :
    (∀ i, ∀ᵐ ω ∂μ, |(∑ j ∈ Finset.range k, X i j ω) / k| ≤ 1 / w) ∧
    ∀ ε δ : ℝ, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 → 2 / w ≤ k →
      (3.9 + 2 * ε) * Real.log (2 / δ) / ε ^ 2 ≤ r →
      ProbabilityTheory.iIndepFun (fun i ω => (∑ j ∈ Finset.range k, X i j ω) / k) μ →
      μ {ω | ε < |(∑ i, (∑ j ∈ Finset.range k, X i j ω) / k) / r -
          ∫ ω', (∑ i, (∑ j ∈ Finset.range k, X i j ω') / k) / r ∂μ|} ≤ ENNReal.ofReal δ := by
  refine ⟨fun i => ae_of_all _ (fun ω => Y_bound w hw0 (X i) (hXv i) k hk ω), ?_⟩
  intro ε δ hε hε1 hδ hδ1 hkw hr hind
  set Y : Fin r → Ω → ℝ := fun i ω => (∑ j ∈ Finset.range k, X i j ω) / k with hY
  set m : Fin r → ℝ := fun i => ∫ ω, Y i ω ∂μ with hm
  have hYbd : ∀ i ω, |Y i ω| ≤ 1 / w := fun i ω => Y_bound w hw0 (X i) (hXv i) k hk ω
  have hYm : ∀ i, Measurable (Y i) := fun i =>
    (Finset.measurable_sum _ (fun j _ => hXm i j)).div_const _
  have hYint : ∀ i, Integrable (Y i) μ := by
    intro i
    apply Integrable.of_bound (hYm i).aestronglyMeasurable (1 / w)
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs]
    exact hYbd i ω
  have hmC : ∀ i, |m i| ≤ 1 / w := by
    intro i
    simp only [hm]
    calc |∫ ω, Y i ω ∂μ| ≤ ∫ ω, |Y i ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, 1 / w ∂μ := integral_mono (hYint i).abs (integrable_const _) (hYbd i)
      _ = 1 / w := by simp [Measure.real]
  -- `r > 0`
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hrpos : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hr
  -- the mean of the average
  have hO : ∫ ω', (∑ i, (∑ j ∈ Finset.range k, X i j ω') / k) / r ∂μ = (∑ i, m i) / r := by
    rw [integral_div, integral_finsetSum _ (fun i _ => hYint i)]
  -- the event splits into two tails
  have hevent : {ω | ε < |(∑ i, (∑ j ∈ Finset.range k, X i j ω) / k) / r -
      ∫ ω', (∑ i, (∑ j ∈ Finset.range k, X i j ω') / k) / r ∂μ|} ⊆
      {ω | r * ε ≤ ∑ i, (1 : ℝ) * (Y i ω - m i)} ∪ {ω | r * ε ≤ ∑ i, (-1 : ℝ) * (Y i ω - m i)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    rw [hO] at hω
    have hdiff : (∑ i, (∑ j ∈ Finset.range k, X i j ω) / k) / r - (∑ i, m i) / r =
        (∑ i, (Y i ω - m i)) / r := by
      rw [Finset.sum_sub_distrib, sub_div]
    rw [hdiff, abs_div, abs_of_pos hrpos, lt_div_iff₀ hrpos] at hω
    rcases le_or_gt 0 (∑ i, (Y i ω - m i)) with h | h
    · left
      simp only [Set.mem_setOf_eq, one_mul]
      rw [abs_of_nonneg h] at hω
      linarith
    · right
      simp only [Set.mem_setOf_eq, neg_one_mul, Finset.sum_neg_distrib]
      rw [abs_of_neg h] at hω
      linarith
  -- Chernoff parameters
  set lam := ε / (1.95 + ε) with hlam
  have hl0 : 0 ≤ lam := by positivity
  have hl1 : lam ≤ 0.205 := by
    rw [hlam, div_le_iff₀ (by positivity)]
    norm_num
    linarith
  set B := 1.95 * lam ^ 2 / (2 * (1 - lam)) with hB
  have hmgf : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ i,
      ∫ ω, Real.exp (lam * (σ * (Y i ω - m i))) ∂μ ≤ Real.exp B := by
    intro σ hσ i
    exact block_mgf μ w hw0 (X i) (hXm i) (hXv i) (hcond i) k hk hkw lam hl0 hl1 σ hσ
  have hval : Real.exp (-lam * (r * ε)) * Real.exp B ^ r ≤ δ / 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have halg : -lam * (r * ε) + r * B = -(r * ε ^ 2 / (2 * (1.95 + ε))) := by
      rw [hB, hlam]
      field_simp
      ring
    rw [halg]
    have hge : Real.log (2 / δ) ≤ r * ε ^ 2 / (2 * (1.95 + ε)) := by
      rw [le_div_iff₀ (by positivity)]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).mp hr
      nlinarith
    calc Real.exp (-(r * ε ^ 2 / (2 * (1.95 + ε)))) ≤ Real.exp (-Real.log (2 / δ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = δ / 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
  have htail : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      μ.real {ω | r * ε ≤ ∑ i, σ * (Y i ω - m i)} ≤ δ / 2 := by
    intro σ hσ
    have hσabs : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    exact le_trans (tail μ r Y hYm (1 / w) hYbd m hmC hind σ hσabs lam hl0 B (hmgf σ hσ) (r * ε))
      hval
  have h1 := htail 1 (Or.inl rfl)
  have h2 := htail (-1) (Or.inr rfl)
  calc μ {ω | ε < |(∑ i, (∑ j ∈ Finset.range k, X i j ω) / k) / r -
        ∫ ω', (∑ i, (∑ j ∈ Finset.range k, X i j ω') / k) / r ∂μ|}
      ≤ μ ({ω | r * ε ≤ ∑ i, (1 : ℝ) * (Y i ω - m i)} ∪
          {ω | r * ε ≤ ∑ i, (-1 : ℝ) * (Y i ω - m i)}) := measure_mono hevent
    _ ≤ μ {ω | r * ε ≤ ∑ i, (1 : ℝ) * (Y i ω - m i)} +
          μ {ω | r * ε ≤ ∑ i, (-1 : ℝ) * (Y i ω - m i)} := measure_union_le _ _
    _ = ENNReal.ofReal (μ.real {ω | r * ε ≤ ∑ i, (1 : ℝ) * (Y i ω - m i)}) +
          ENNReal.ofReal (μ.real {ω | r * ε ≤ ∑ i, (-1 : ℝ) * (Y i ω - m i)}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
        add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
