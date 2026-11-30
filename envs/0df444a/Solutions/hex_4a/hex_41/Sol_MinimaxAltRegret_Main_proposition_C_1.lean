-- Prove2me | solution 1 for MinimaxAltRegret.Main.proposition_C_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:13:47.886107+00:00
-- url     : https://prove2.me/submissions/0e2e5b16-9441-45cb-841c-94180613cf39

import Mathlib
import Definitions.hex_c3.hex_de.Def_MinimaxAltRegret_Main_Sampling
import Definitions.hex_ba.hex_eb.Def_MinimaxAltRegret_Main_LowerConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main

section C1
variable {d : ℕ} {X : Set (Point d)}

lemma C1_vol (hX : convexBody X) : 0 < volume X ∧ volume X < ⊤ := by
  obtain ⟨hc, _, hi⟩ := hX
  refine ⟨?_, hc.measure_lt_top⟩
  obtain ⟨x, hx⟩ := hi
  have := (isOpen_interior).measure_pos (μ := volume) ⟨x, hx⟩
  exact lt_of_lt_of_le this (measure_mono interior_subset)

lemma C1_fin (hX : convexBody X) : IsFiniteMeasure (bodyMeasure X) := by
  unfold bodyMeasure; exact isFiniteMeasure_restrict.2 (C1_vol hX).2.ne

lemma C1_aesm (hX : convexBody X) {g : Point d → ℝ}
    (hg : ConvexOn ℝ X g) : AEStronglyMeasurable g (bodyMeasure X) := by
  have hae : interior X =ᵐ[volume] X := by
    refine (ae_eq_set).2 ⟨?_, ?_⟩
    · simp [Set.sdiff_eq_empty.2 interior_subset]
    · apply measure_mono_null _ (hX.2.1.addHaar_frontier volume)
      intro x hx
      exact ⟨subset_closure hx.1, hx.2⟩
  unfold bodyMeasure
  rw [← Measure.restrict_congr_set hae]
  exact (hg.continuousOn_interior).aestronglyMeasurable isOpen_interior.measurableSet

lemma C1_ae (hX : convexBody X) {P : Point d → Prop} (h : ∀ x ∈ X, P x) :
    ∀ᵐ x ∂bodyMeasure X, P x := by
  unfold bodyMeasure
  exact (ae_restrict_mem₀ hX.1.isClosed.measurableSet.nullMeasurableSet).mono h

lemma C1_int (hX : convexBody X) {g : Point d → ℝ} (hg : AEStronglyMeasurable g (bodyMeasure X))
    {C : ℝ} (hb : ∀ x ∈ X, |g x| ≤ C) : Integrable g (bodyMeasure X) := by
  have := C1_fin hX
  refine Integrable.mono' (integrable_const C) hg ?_
  exact C1_ae hX (fun x hx => by rw [Real.norm_eq_abs]; exact hb x hx)

theorem C1_general (hX : convexBody X) (R ℓ : Point d → ℝ)
    (hRm : AEStronglyMeasurable R (bodyMeasure X)) (B : ℝ) (hRb : ∀ x ∈ X, |R x| ≤ B)
    (hℓm : AEStronglyMeasurable ℓ (bodyMeasure X)) (hℓb : ∀ x ∈ X, ℓ x ∈ Set.Icc (-1:ℝ) 1) :
    bodyDensity X (continuousCorrection X (1/10) R ℓ) ∧
      (∀ x ∈ X, 0 < continuousGamma X (1/10) R ℓ x ∧ continuousGamma X (1/10) R ℓ x < 2) ∧
      Integrable (fun x => continuousCorrection X (1/10) R ℓ x • x) (bodyMeasure X) := by
  have hfin := C1_fin hX
  set μ := bodyMeasure X with hμ
  obtain ⟨hv0, hvt⟩ := C1_vol hX
  have hμpos : 0 < μ.real Set.univ := by
    rw [hμ]; unfold bodyMeasure
    rw [Measure.real, Measure.restrict_apply_univ]; exact ENNReal.toReal_pos hv0.ne' hvt.ne
  set E : Point d → ℝ := fun x => Real.exp ((1/10) * R x) with hE
  have hEm : AEStronglyMeasurable E μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hRm.const_mul _)
  have hEb : ∀ x ∈ X, |E x| ≤ Real.exp ((1/10) * B) := by
    intro x hx; rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by have := (abs_le.1 (hRb x hx)).2; linarith)
  have hEi : Integrable E μ := C1_int hX hEm hEb
  set Z := ∫ x, E x ∂μ with hZ
  have hZpos : 0 < Z := by
    have h1 : ∫ x, Real.exp ((1/10) * (-B)) ∂μ ≤ Z :=
      integral_mono_ae (integrable_const _) hEi (C1_ae hX (fun x hx =>
        Real.exp_le_exp.2 (by have := (abs_le.1 (hRb x hx)).1; linarith)))
    rw [integral_const, smul_eq_mul] at h1
    have : 0 < μ.real Set.univ * Real.exp ((1/10) * (-B)) := mul_pos hμpos (Real.exp_pos _)
    linarith
  have hq : continuousEW X (1/10) R = fun x => E x / Z := rfl
  set q := continuousEW X (1/10) R with hqdef
  have hqpos : ∀ x, 0 < q x := fun x => by rw [hq]; exact div_pos (Real.exp_pos _) hZpos
  have hqm : AEStronglyMeasurable q μ := by rw [hq]; exact (hEm.mul (aestronglyMeasurable_const (b := Z⁻¹))).congr (Filter.Eventually.of_forall (fun x => by simp [div_eq_mul_inv]))
  set K := Real.exp ((1/10) * B) / Z with hK
  have hqb : ∀ x ∈ X, |q x| ≤ K := by
    intro x hx; rw [hq, abs_div, abs_of_pos hZpos]
    exact div_le_div_of_nonneg_right (hEb x hx) hZpos.le
  have hqi : Integrable q μ := C1_int hX hqm hqb
  have hq1 : ∫ x, q x ∂μ = 1 := by
    rw [hq, integral_div, ← hZ, div_self hZpos.ne']
  have hqℓi : Integrable (fun x => q x * ℓ x) μ := by
    refine C1_int hX (hqm.mul hℓm) (C := K) (fun x hx => ?_)
    rw [abs_mul]
    have := hℓb x hx
    have h2 : |ℓ x| ≤ 1 := abs_le.2 this
    calc |q x| * |ℓ x| ≤ K * 1 := mul_le_mul (hqb x hx) h2 (abs_nonneg _)
          ((abs_nonneg _).trans (hqb x hx))
      _ = K := mul_one K
  set m := continuousMean X q ℓ with hmdef
  have hm : m = ∫ x, q x * ℓ x ∂μ := rfl
  have hmb : m ∈ Set.Icc (-1:ℝ) 1 := by
    constructor
    · have h1 : ∫ x, q x * (-1) ∂μ ≤ m := integral_mono_ae (hqi.mul_const _) hqℓi
        (C1_ae hX (fun x hx => mul_le_mul_of_nonneg_left (hℓb x hx).1 (hqpos x).le))
      rw [integral_mul_const, hq1] at h1; linarith
    · have h1 : m ≤ ∫ x, q x * 1 ∂μ := integral_mono_ae hqℓi (hqi.mul_const _)
        (C1_ae hX (fun x hx => mul_le_mul_of_nonneg_left (hℓb x hx).2 (hqpos x).le))
      rw [integral_mul_const, hq1] at h1; linarith
  have hab : ∀ x ∈ X, ℓ x - m ∈ Set.Icc (-2:ℝ) 2 := by
    intro x hx; have := hℓb x hx
    constructor <;> linarith [hmb.1, hmb.2, this.1, this.2]
  have hq2i : Integrable (fun x => q x * (ℓ x - m)^2) μ := by
    refine C1_int hX (hqm.mul ((hℓm.sub aestronglyMeasurable_const).pow 2)) (C := K * 4)
      (fun x hx => ?_)
    rw [abs_mul]
    have h3 := hab x hx
    have h2 : |(ℓ x - m)^2| ≤ 4 := by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [h3.1, h3.2]
    exact mul_le_mul (hqb x hx) h2 (abs_nonneg _) ((abs_nonneg _).trans (hqb x hx))
  set H := continuousVariance X q ℓ with hHdef
  have hH : H = ∫ x, q x * (ℓ x - m)^2 ∂μ := rfl
  have hH0 : 0 ≤ H := integral_nonneg (fun x => mul_nonneg (hqpos x).le (sq_nonneg _))
  have hH4 : H ≤ 4 := by
    have h1 : H ≤ ∫ x, q x * 4 ∂μ := integral_mono_ae hq2i (hqi.mul_const _)
      (C1_ae hX (fun x hx => by
        have h3 := hab x hx
        exact mul_le_mul_of_nonneg_left (by nlinarith [h3.1, h3.2]) (hqpos x).le))
    rw [integral_mul_const, hq1] at h1; linarith
  have hΓ : ∀ x, continuousGamma X (1/10) R ℓ x =
      1 - 4*(1/10)*(ℓ x - m) - 2*(1/10)^2*((ℓ x - m)^2 - H) := fun x => rfl
  have hΓb : ∀ x ∈ X, 0 < continuousGamma X (1/10) R ℓ x ∧ continuousGamma X (1/10) R ℓ x < 2 := by
    intro x hx; rw [hΓ]; have h3 := hab x hx
    constructor <;> nlinarith [h3.1, h3.2]
  have hp : ∀ x, continuousCorrection X (1/10) R ℓ x =
      q x - (4*(1/10)) * (q x * ℓ x) + (4*(1/10)*m + 2*(1/10)^2*H) * q x
        - (2*(1/10)^2) * (q x * (ℓ x - m)^2) := by
    intro x; simp only [continuousCorrection]; rw [hΓ]; ring
  have hpfun : continuousCorrection X (1/10) R ℓ = fun x =>
      q x - (4*(1/10)) * (q x * ℓ x) + (4*(1/10)*m + 2*(1/10)^2*H) * q x
        - (2*(1/10)^2) * (q x * (ℓ x - m)^2) := funext hp
  have hpi : Integrable (continuousCorrection X (1/10) R ℓ) μ := by
    rw [hpfun]
    exact ((hqi.sub (hqℓi.const_mul _)).add (hqi.const_mul _)).sub (hq2i.const_mul _)
  have hpint : ∫ x, continuousCorrection X (1/10) R ℓ x ∂μ = 1 := by
    rw [hpfun, integral_sub, integral_add, integral_sub, integral_const_mul, integral_const_mul,
      integral_const_mul, hq1, ← hm, ← hH]
    · ring
    · exact hqi
    · exact hqℓi.const_mul _
    · exact hqi.sub (hqℓi.const_mul _)
    · exact hqi.const_mul _
    · exact (hqi.sub (hqℓi.const_mul _)).add (hqi.const_mul _)
    · exact hq2i.const_mul _
  have hpnn : ∀ x ∈ X, 0 ≤ continuousCorrection X (1/10) R ℓ x := by
    intro x hx
    exact mul_nonneg (hqpos x).le (hΓb x hx).1.le
  refine ⟨⟨hpi, hpnn, hpint⟩, hΓb, ?_⟩
  -- integrability of p • x
  obtain ⟨M, hM⟩ := hX.1.isBounded.exists_norm_le
  have hpb : ∀ x ∈ X, |continuousCorrection X (1/10) R ℓ x| ≤ K * 2 := by
    intro x hx
    simp only [continuousCorrection]
    rw [abs_mul]
    have := hΓb x hx
    exact mul_le_mul (hqb x hx) (by rw [abs_of_pos this.1]; exact this.2.le) (abs_nonneg _)
      ((abs_nonneg _).trans (hqb x hx))
  refine Integrable.mono' (integrable_const ((K*2) * M))
    (hpi.aestronglyMeasurable.smul aestronglyMeasurable_id) ?_
  refine C1_ae hX (fun x hx => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hpb x hx) (hM x hx) (norm_nonneg _) ((abs_nonneg _).trans (hpb x hx))

lemma C1_padded (hX : convexBody X) {T : ℕ} {f : ℕ → Point d → ℝ}
    (hf : convexLosses X T f) (s : ℕ) :
    AEStronglyMeasurable (continuousPadded T f s) (bodyMeasure X) ∧
      ∀ x ∈ X, continuousPadded T f s x ∈ Set.Icc (-1:ℝ) 1 := by
  unfold continuousPadded
  split_ifs with h
  · exact ⟨C1_aesm hX (hf s h).1, (hf s h).2⟩
  · exact ⟨aestronglyMeasurable_const, fun x _ => by simp⟩

lemma C1_previous (hX : convexBody X) {T : ℕ} {f : ℕ → Point d → ℝ}
    (hf : convexLosses X T f) (s : ℕ) :
    AEStronglyMeasurable (continuousPrevious T f s) (bodyMeasure X) ∧
      ∀ x ∈ X, continuousPrevious T f s x ∈ Set.Icc (-1:ℝ) 1 := by
  cases s with
  | zero => exact ⟨aestronglyMeasurable_const, fun x _ => by simp [continuousPrevious]⟩
  | succ k => exact C1_padded hX hf k

lemma C1_score (hX : convexBody X) {T : ℕ} {f : ℕ → Point d → ℝ}
    (hf : convexLosses X T f) (t : ℕ) :
    AEStronglyMeasurable (continuousScore T f t) (bodyMeasure X) ∧
      ∀ x ∈ X, |continuousScore T f t x| ≤ 2 * t := by
  constructor
  · have : continuousScore T f t = fun x =>
        -∑ s ∈ Finset.range t, (continuousPrevious T f s x + continuousPadded T f s x) := rfl
    rw [this]
    refine AEStronglyMeasurable.neg ?_
    exact Finset.aestronglyMeasurable_fun_sum _ (fun s _ =>
      (C1_previous hX hf s).1.add (C1_padded hX hf s).1)
  · intro x hx
    simp only [continuousScore, abs_neg]
    calc |∑ s ∈ Finset.range t, (continuousPrevious T f s x + continuousPadded T f s x)|
        ≤ ∑ s ∈ Finset.range t, |continuousPrevious T f s x + continuousPadded T f s x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Finset.range t, (2:ℝ) := by
          apply Finset.sum_le_sum; intro s _
          have h1 := (C1_previous hX hf s).2 x hx
          have h2 := (C1_padded hX hf s).2 x hx
          rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      _ = 2 * t := by simp; ring

end C1

theorem C_prop_C_1 (d T : ℕ) (hd : 0 < d) (hT : 0 < T)
    (X : Set (Point d)) (hX : convexBody X) (f : ℕ → Point d → ℝ)
    (hf : convexLosses X T f) :
    ∀ t ≤ T, bodyDensity X (continuousDensity X T f t) ∧
      (∀ x ∈ X, 0 < continuousGamma X (1/10) (continuousScore T f t)
        (continuousPrevious T f t) x ∧
        continuousGamma X (1/10) (continuousScore T f t) (continuousPrevious T f t) x < 2) ∧
      Integrable (fun x => continuousDensity X T f t x • x) (bodyMeasure X) := by
  intro t _
  exact C1_general hX _ _ (C1_score hX hf t).1 _ (C1_score hX hf t).2
    (C1_previous hX hf t).1 (C1_previous hX hf t).2

end MinimaxAltRegret.Main

open MinimaxAltRegret.Main in
theorem solution (d T : ℕ) (hd : 0 < d) (hT : 0 < T)
    (X : Set (Point d)) (hX : convexBody X) (f : ℕ → Point d → ℝ)
    (hf : convexLosses X T f) :
    ∀ t ≤ T, bodyDensity X (continuousDensity X T f t) ∧
      (∀ x ∈ X, 0 < continuousGamma X (1/10) (continuousScore T f t)
        (continuousPrevious T f t) x ∧
        continuousGamma X (1/10) (continuousScore T f t) (continuousPrevious T f t) x < 2) ∧
      Integrable (fun x => continuousDensity X T f t x • x) (bodyMeasure X) :=
  C_prop_C_1 d T hd hT X hX f hf
