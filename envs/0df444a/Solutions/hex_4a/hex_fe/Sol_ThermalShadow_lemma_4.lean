-- Prove2me | solution 1 for ThermalShadow.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:54:35.038665+00:00
-- url     : https://prove2.me/submissions/a8859871-9185-46bf-b3a9-5f52adcd3231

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

lemma part1 (w : ℝ) (hw0 : 0 < w) (X : ℕ → Ω → ℝ) (hXm : ∀ i, Measurable (X i))
    (hXv : ∀ i ω, X i ω = -1 / w ∨ X i ω = 0 ∨ X i ω = 1 / w)
    (hcond : ∀ i, μ[(fun ω => if X i ω ≠ 0 then (1 : ℝ) else 0) | ThermalShadow.pastSigma X i]
      ≤ᵐ[μ] fun _ => 2 / Real.sqrt 3 * w)
    (k : ℕ) (hk : 1 ≤ k) :
    ∫ ω, ((∑ i ∈ Finset.range k, X i ω) / k) ^ 2 ∂μ ≤ 4 / 3 + 2 / (Real.sqrt 3 * k * w) := by
  set π := 2 / Real.sqrt 3 * w with hπ
  have hcond' : ∀ i, μ[Bi X i | ThermalShadow.pastSigma X i] ≤ᵐ[μ] fun _ => π := hcond
  have hπ0 : 0 ≤ π := by positivity
  have hB1 : ∀ i, ∫ ω, Bi X i ω ∂μ ≤ π := by
    intro i
    have h := key_cond μ X hXm i π (hcond' i) (fun _ => 1) stronglyMeasurable_const
      (fun _ => zero_le_one) 1 (fun _ => le_rfl)
    have hu : μ.real Set.univ = 1 := by simp [Measure.real]
    simp only [one_mul, integral_const, hu, smul_eq_mul, mul_one] at h
    exact h
  have hB2 : ∀ i j, i < j → ∫ ω, Bi X i ω * Bi X j ω ∂μ ≤ π * π := by
    intro i j hij
    have h := key_cond μ X hXm j π (hcond' j) (Bi X i) (Bi_meas_past X hij) (Bi_nonneg X i) 1
      (Bi_le_one X i)
    exact le_trans h (mul_le_mul_of_nonneg_left (hB1 i) hπ0)
  have hint : ∀ i j, Integrable (fun ω => X i ω * X j ω) μ := by
    intro i j
    apply Integrable.of_bound (((hXm i).mul (hXm j)).aestronglyMeasurable) (1 / w ^ 2)
    apply ae_of_all
    intro ω
    show ‖X i ω * X j ω‖ ≤ 1 / w ^ 2
    rw [Real.norm_eq_abs, abs_mul, X_abs w hw0 X hXv, X_abs w hw0 X hXv]
    have h1 := Bi_le_one X i ω
    have h2 := Bi_le_one X j ω
    have h3 := Bi_nonneg X i ω
    have h4 := Bi_nonneg X j ω
    have h5 : Bi X i ω * Bi X j ω ≤ 1 := mul_le_one₀ h1 h4 h2
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have hw2 : (0 : ℝ) ≤ w ^ 2 := sq_nonneg w
    nlinarith [h5, hw2]
  have hintB : ∀ i j, Integrable (fun ω => Bi X i ω * Bi X j ω) μ := by
    intro i j
    apply Integrable.of_bound (((Bi_meas X hXm i).mul (Bi_meas X hXm j)).aestronglyMeasurable) 1
    apply ae_of_all
    intro ω
    show ‖Bi X i ω * Bi X j ω‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Bi_nonneg X i ω) (Bi_nonneg X j ω))]
    have h1 := Bi_le_one X i ω
    have h2 := Bi_le_one X j ω
    have h3 := Bi_nonneg X i ω
    nlinarith
  have hdiag : ∀ i, ∫ ω, X i ω * X i ω ∂μ ≤ π / w ^ 2 := by
    intro i
    simp only [X_sq w hw0 X hXv]
    rw [integral_div]
    exact div_le_div_of_nonneg_right (hB1 i) (by positivity)
  have hoff : ∀ i j, i ≠ j → ∫ ω, X i ω * X j ω ∂μ ≤ π * π / w ^ 2 := by
    intro i j hij
    have hle : ∫ ω, X i ω * X j ω ∂μ ≤ ∫ ω, Bi X i ω * Bi X j ω / w ^ 2 ∂μ :=
      integral_mono (hint i j) ((hintB i j).div_const _) (fun ω => XX_le w hw0 X hXv i j ω)
    rw [integral_div] at hle
    refine le_trans hle (div_le_div_of_nonneg_right ?_ (by positivity))
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hB2 i j h
    · have := hB2 j i h
      simp only [mul_comm (Bi X i _)] at this ⊢
      exact this
  -- expand the square
  have hexp : ∀ ω, ((∑ i ∈ Finset.range k, X i ω) / k) ^ 2 =
      (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, X i ω * X j ω) / (k : ℝ) ^ 2 := by
    intro ω
    rw [div_pow, sq, Finset.sum_mul_sum]
  simp only [hexp]
  rw [integral_div, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  simp only [integral_finsetSum _ (fun j _ => hint _ j)]
  have hrow : ∀ i ∈ Finset.range k, ∑ j ∈ Finset.range k, ∫ ω, X i ω * X j ω ∂μ ≤
      π / w ^ 2 + ((k : ℝ) - 1) * (π * π / w ^ 2) := by
    intro i hi
    rw [← Finset.add_sum_erase _ _ hi]
    apply add_le_add (hdiag i)
    calc ∑ j ∈ (Finset.range k).erase i, ∫ ω, X i ω * X j ω ∂μ
        ≤ ∑ j ∈ (Finset.range k).erase i, π * π / w ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          exact hoff i j (Finset.ne_of_mem_erase hj).symm
      _ = ((k : ℝ) - 1) * (π * π / w ^ 2) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hi, Finset.card_range, nsmul_eq_mul]
          push_cast [hk]
          ring
  have htot := Finset.sum_le_sum hrow
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htot
  have hπw : π / w ^ 2 = 2 / (Real.sqrt 3 * w) := by
    rw [hπ]; field_simp
  have hππ : π * π / w ^ 2 = 4 / 3 := by
    rw [hπ]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp
    nlinarith [h3]
  rw [hπw, hππ] at htot
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ (by positivity)]
  have hgoal : (k : ℝ) * (2 / (Real.sqrt 3 * w) + ((k : ℝ) - 1) * (4 / 3)) ≤
      (4 / 3 + 2 / (Real.sqrt 3 * k * w)) * (k : ℝ) ^ 2 := by
    have h1 : (k : ℝ) * (2 / (Real.sqrt 3 * w)) = 2 / (Real.sqrt 3 * k * w) * (k : ℝ) ^ 2 := by
      field_simp
    nlinarith [h1]
  linarith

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


open L4T in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (X : ℕ → Ω → ℝ) (hXm : ∀ i, Measurable (X i))
    (hXv : ∀ i ω, X i ω = -1 / w ∨ X i ω = 0 ∨ X i ω = 1 / w)
    (hcond : ∀ i, μ[(fun ω => if X i ω ≠ 0 then (1 : ℝ) else 0) | ThermalShadow.pastSigma X i]
      ≤ᵐ[μ] fun _ => 2 / Real.sqrt 3 * w)
    (k : ℕ) (hk : 1 ≤ k) :
    (∫ ω, ((∑ i ∈ Finset.range k, X i ω) / k) ^ 2 ∂μ ≤ 4 / 3 + 2 / (Real.sqrt 3 * k * w)) ∧
    ∀ q : ℝ, 0 < q →
      ∫ ω, |(∑ i ∈ Finset.range k, X i ω) / k| ^ q ∂μ ≤
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (min 1 (2 / Real.sqrt 3 * w)) ^ j *
          (1 - min 1 (2 / Real.sqrt 3 * w)) ^ (k - j) * ((j : ℝ) / (k * w)) ^ q := by
  refine ⟨part1 μ w hw0 X hXm hXv hcond k hk, fun q hq => ?_⟩
  set π := min 1 (2 / Real.sqrt 3 * w) with hπ
  have hπ0 : 0 ≤ π := le_min zero_le_one (by positivity)
  have hπ1 : π ≤ 1 := min_le_left _ _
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
  set φ : ℕ → ℝ := fun j => ((j : ℝ) / (k * w)) ^ q with hφ
  have hφmono : Monotone φ := by
    intro a b hab
    apply Real.rpow_le_rpow (by positivity) _ hq.le
    exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)
  have hdom := domination μ X hXm π hπ0 hπ1 hπc k φ hφmono
  have hsumB : ∀ ω, ∑ i ∈ Finset.range k, Bi X i ω = (Ncount X k ω : ℝ) := by
    intro ω
    unfold Bi Ncount
    rw [Finset.sum_boole]
  have hpt : ∀ ω, |(∑ i ∈ Finset.range k, X i ω) / k| ^ q ≤ φ (Ncount X k ω) := by
    intro ω
    apply Real.rpow_le_rpow (abs_nonneg _) _ hq.le
    rw [abs_div, abs_of_pos hkpos]
    have h1 : |∑ i ∈ Finset.range k, X i ω| ≤ ∑ i ∈ Finset.range k, |X i ω| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ Finset.range k, |X i ω| = (Ncount X k ω : ℝ) / w := by
      simp only [X_abs w hw0 X hXv]
      rw [← Finset.sum_div, hsumB]
    rw [h2] at h1
    calc |∑ i ∈ Finset.range k, X i ω| / k ≤ (Ncount X k ω : ℝ) / w / k :=
          div_le_div_of_nonneg_right h1 hkpos.le
      _ = (Ncount X k ω : ℝ) / (k * w) := by field_simp
  have hmeasS : Measurable (fun ω => |(∑ i ∈ Finset.range k, X i ω) / k| ^ q) := by
    have : Measurable (fun ω => ∑ i ∈ Finset.range k, X i ω) :=
      Finset.measurable_sum _ (fun i _ => hXm i)
    exact ((this.div_const _).abs).pow_const q
  have hintS : Integrable (fun ω => |(∑ i ∈ Finset.range k, X i ω) / k| ^ q) μ := by
    apply Integrable.of_bound hmeasS.aestronglyMeasurable (φ k)
    apply ae_of_all
    intro ω
    show ‖|(∑ i ∈ Finset.range k, X i ω) / k| ^ q‖ ≤ φ k
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    exact le_trans (hpt ω) (hφmono (Ncount_le X k ω))
  calc ∫ ω, |(∑ i ∈ Finset.range k, X i ω) / k| ^ q ∂μ
      ≤ ∫ ω, φ (Ncount X k ω) ∂μ := integral_mono hintS (int_comp_N μ X hXm k φ) hpt
    _ ≤ _ := hdom
