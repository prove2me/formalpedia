-- Prove2me | solution 1 for ExplainInfoDesign.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:48:56.791778+00:00
-- url     : https://prove2.me/submissions/584fadde-81ef-460b-92d0-b33c1ea07269

import Mathlib
import Definitions.hex_f8.hex_f1.Def_ExplainInfoDesign_Halfspace
open MeasureTheory Set

namespace EIDL43

variable {m : ℕ}

noncomputable def Lf (μ₀ l θ : Fin m → ℝ) : ℝ := ∑ k, l k * (θ k - μ₀ k)

lemma Lf_cont (μ₀ l : Fin m → ℝ) : Continuous (Lf μ₀ l) := by
  unfold Lf; fun_prop

lemma Lf_meas (μ₀ l : Fin m → ℝ) : Measurable (Lf μ₀ l) := (Lf_cont μ₀ l).measurable

lemma Lf_add (μ₀ l l' θ : Fin m → ℝ) : Lf μ₀ (l + l') θ = Lf μ₀ l θ + Lf μ₀ l' θ := by
  simp [Lf, add_mul, Finset.sum_add_distrib]

lemma Lf_smul (μ₀ l θ : Fin m → ℝ) (t : ℝ) : Lf μ₀ (t • l) θ = t * Lf μ₀ l θ := by
  simp [Lf, Finset.mul_sum, mul_assoc]

lemma Lf_sub (μ₀ l l' θ : Fin m → ℝ) : Lf μ₀ l θ - Lf μ₀ l' θ = Lf μ₀ (l - l') θ := by
  simp [Lf, sub_mul, Finset.sum_sub_distrib]

lemma Lf_neg (μ₀ l θ : Fin m → ℝ) : Lf μ₀ (-l) θ = - Lf μ₀ l θ := by
  simp [Lf, Finset.sum_neg_distrib]

lemma Lf_zero (μ₀ θ : Fin m → ℝ) : Lf μ₀ 0 θ = 0 := by simp [Lf]

lemma Lf_single (μ₀ θ : Fin m → ℝ) (k : Fin m) : Lf μ₀ (Pi.single k 1) θ = θ k - μ₀ k := by
  simp [Lf, Pi.single_apply]

noncomputable def Rb (μ₀ : Fin m → ℝ) : ℝ := ∑ k, (1 + |μ₀ k|)

lemma Rb_nonneg (μ₀ : Fin m → ℝ) : 0 ≤ Rb μ₀ :=
  Finset.sum_nonneg fun k _ => by positivity

lemma abs_coord_le (μ₀ θ : Fin m → ℝ) (hθ : θ ∈ Icc (0 : Fin m → ℝ) 1) (k : Fin m) :
    |θ k - μ₀ k| ≤ 1 + |μ₀ k| := by
  have h0 : 0 ≤ θ k := hθ.1 k
  have h1 : θ k ≤ 1 := hθ.2 k
  calc |θ k - μ₀ k| ≤ |θ k| + |μ₀ k| := abs_sub _ _
    _ ≤ 1 + |μ₀ k| := by rw [abs_of_nonneg h0]; linarith

lemma abs_Lf_le (μ₀ l θ : Fin m → ℝ) (hθ : θ ∈ Icc (0 : Fin m → ℝ) 1) :
    |Lf μ₀ l θ| ≤ ‖l‖ * Rb μ₀ := by
  unfold Lf Rb
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  have h1 : |l k| ≤ ‖l‖ := by simpa using norm_le_pi_norm l k
  exact mul_le_mul h1 (abs_coord_le μ₀ θ hθ k) (abs_nonneg _) (norm_nonneg _)

noncomputable def lin (v : Fin m → ℝ) : (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun θ := ∑ k, v k * θ k
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring

lemma Lf_eq_lin (μ₀ v θ : Fin m → ℝ) : Lf μ₀ v θ = lin v θ - lin v μ₀ := by
  simp [Lf, lin, mul_sub, Finset.sum_sub_distrib]

lemma lin_ne_zero {v : Fin m → ℝ} (hv : v ≠ 0) : lin v ≠ 0 := by
  intro h
  apply hv
  funext k
  have := congrArg (fun f : (Fin m → ℝ) →ₗ[ℝ] ℝ => f (Pi.single k 1)) h
  simpa [lin, Pi.single_apply] using this

lemma hyper_null (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) (hf : f ≠ 0) (s : ℝ) :
    volume {θ : Fin m → ℝ | f θ = s} = 0 := by
  by_cases h : ∃ p, f p = s
  · obtain ⟨p, rfl⟩ := h
    have hk : (LinearMap.ker f) ≠ ⊤ := by rwa [Ne, LinearMap.ker_eq_top]
    have : {θ | f θ = f p} = (fun θ => θ + (-p)) ⁻¹' (LinearMap.ker f : Set (Fin m → ℝ)) := by
      ext θ
      simp only [mem_setOf_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, map_add, map_neg]
      rw [← sub_eq_add_neg, sub_eq_zero]
    rw [this, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume _ hk
  · have : {θ | f θ = s} = ∅ := by
      ext θ; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact fun hθ => h ⟨θ, hθ⟩
    simp [this]

section Meas

variable (ν : Measure (Fin m → ℝ)) [IsFiniteMeasure ν] (μ₀ : Fin m → ℝ)

lemma level_null (hac : ν ≪ volume) {v : Fin m → ℝ} (hv : v ≠ 0) (r : ℝ) :
    ν {θ | Lf μ₀ v θ = r} = 0 := by
  apply hac
  have : {θ | Lf μ₀ v θ = r} = {θ | lin v θ = r + lin v μ₀} := by
    ext θ; simp only [mem_setOf_eq, Lf_eq_lin]; constructor <;> intro h <;> linarith
  rw [this]; exact hyper_null _ (lin_ne_zero hv) _

variable {ν}

lemma int_cube (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) {g : (Fin m → ℝ) → ℝ}
    (hg : Measurable g) (C : ℝ) (hC : ∀ θ ∈ Icc (0 : Fin m → ℝ) 1, |g θ| ≤ C) : Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (hcube.mono fun θ h => by rw [Real.norm_eq_abs]; exact hC θ h)

noncomputable def Dfun (ν : Measure (Fin m → ℝ)) (μ₀ l : Fin m → ℝ) : ℝ :=
  ∫ θ, max (1 - Lf μ₀ l θ) 0 ∂ν

lemma int_max (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) (l : Fin m → ℝ) :
    Integrable (fun θ => max (1 - Lf μ₀ l θ) 0) ν := by
  refine int_cube hcube ((measurable_const.sub (Lf_meas μ₀ l)).max measurable_const)
    (1 + ‖l‖ * Rb μ₀) fun θ hθ => ?_
  have := abs_Lf_le μ₀ l θ hθ
  rw [abs_le] at this ⊢
  constructor
  · have : 0 ≤ max (1 - Lf μ₀ l θ) 0 := le_max_right _ _
    nlinarith [norm_nonneg l, Rb_nonneg μ₀]
  · apply max_le <;> nlinarith [norm_nonneg l, Rb_nonneg μ₀]

lemma int_coord (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) {g : (Fin m → ℝ) → ℝ}
    (hg : Measurable g) (hg1 : ∀ θ, |g θ| ≤ 1) (k : Fin m) :
    Integrable (fun θ => g θ * (θ k - μ₀ k)) ν := by
  refine int_cube hcube (hg.mul ((measurable_pi_apply k).sub measurable_const)) (1 + |μ₀ k|)
    fun θ hθ => ?_
  rw [abs_mul]
  calc |g θ| * |θ k - μ₀ k| ≤ 1 * (1 + |μ₀ k|) :=
        mul_le_mul (hg1 θ) (abs_coord_le μ₀ θ hθ k) (abs_nonneg _) zero_le_one
    _ = 1 + |μ₀ k| := one_mul _

lemma int_mul_Lf (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) {g : (Fin m → ℝ) → ℝ}
    (hg : Measurable g) (hg1 : ∀ θ, |g θ| ≤ 1)
    (hmom : ∀ k, ∫ θ, g θ * (θ k - μ₀ k) ∂ν = 0) (l : Fin m → ℝ) :
    ∫ θ, g θ * Lf μ₀ l θ ∂ν = 0 := by
  have : (fun θ => g θ * Lf μ₀ l θ) = fun θ => ∑ k, l k * (g θ * (θ k - μ₀ k)) := by
    funext θ; simp only [Lf, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [this, integral_finset_sum _ fun k _ => (int_coord μ₀ hcube hg hg1 k).const_mul (l k)]
  simp [integral_const_mul, hmom]

lemma weak_dual (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) {g : (Fin m → ℝ) → ℝ}
    (hg : Measurable g) (hg0 : ∀ θ, 0 ≤ g θ) (hg1 : ∀ θ, g θ ≤ 1)
    (hmom : ∀ k, ∫ θ, g θ * (θ k - μ₀ k) ∂ν = 0) (l : Fin m → ℝ) :
    ∫ θ, g θ ∂ν ≤ Dfun ν μ₀ l := by
  have hga : ∀ θ, |g θ| ≤ 1 := fun θ => by rw [abs_le]; constructor <;> linarith [hg0 θ, hg1 θ]
  have hgi : Integrable g ν := int_cube hcube hg 1 fun θ _ => hga θ
  have hgL : Integrable (fun θ => g θ * Lf μ₀ l θ) ν := by
    refine int_cube hcube (hg.mul (Lf_meas μ₀ l)) (‖l‖ * Rb μ₀) fun θ hθ => ?_
    rw [abs_mul]
    calc |g θ| * |Lf μ₀ l θ| ≤ 1 * (‖l‖ * Rb μ₀) :=
          mul_le_mul (hga θ) (abs_Lf_le μ₀ l θ hθ) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc ∫ θ, g θ ∂ν = ∫ θ, (g θ - g θ * Lf μ₀ l θ) ∂ν := by
        rw [integral_sub hgi hgL, int_mul_Lf μ₀ hcube hg hga hmom l, sub_zero]
    _ ≤ Dfun ν μ₀ l := by
        unfold Dfun
        refine integral_mono (hgi.sub hgL) (int_max μ₀ hcube l) fun θ => ?_
        have h0 := hg0 θ; have h1 := hg1 θ
        rcases le_total 0 (1 - Lf μ₀ l θ) with h | h
        · rw [max_eq_left h]; nlinarith
        · rw [max_eq_right h]; nlinarith

lemma cont_int (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1)
    (G : (Fin m → ℝ) → (Fin m → ℝ) → ℝ) (hint : ∀ l, Integrable (G l) ν) (C : ℝ) (hC : 0 ≤ C)
    (hlip : ∀ l l' θ, θ ∈ Icc (0 : Fin m → ℝ) 1 → |G l θ - G l' θ| ≤ C * ‖l - l'‖) :
    Continuous (fun l => ∫ θ, G l θ ∂ν) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (C * ν.real univ)) fun l l' => ?_).continuous
  rw [Real.dist_eq, ← integral_sub (hint l) (hint l'), dist_eq_norm]
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun θ => G l θ - G l' θ)
    (C := C * ‖l - l'‖) (hcube.mono fun θ hθ => by rw [Real.norm_eq_abs]; exact hlip l l' θ hθ)
  rw [Real.norm_eq_abs] at h
  rw [Real.coe_toNNReal _ (mul_nonneg hC measureReal_nonneg)]
  linarith [h, show C * ‖l - l'‖ * ν.real univ = C * ν.real univ * ‖l - l'‖ by ring]

lemma Dfun_cont (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) : Continuous (Dfun ν μ₀) := by
  refine cont_int hcube (fun l θ => max (1 - Lf μ₀ l θ) 0) (int_max μ₀ hcube) (Rb μ₀)
    (Rb_nonneg μ₀) fun l l' θ hθ => ?_
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have := abs_Lf_le μ₀ (l - l') θ hθ
  rw [← Lf_sub] at this
  calc |1 - Lf μ₀ l θ - (1 - Lf μ₀ l' θ)| = |Lf μ₀ l θ - Lf μ₀ l' θ| := by
        rw [← abs_neg]; ring_nf
    _ ≤ _ := by linarith [this, show ‖l - l'‖ * Rb μ₀ = Rb μ₀ * ‖l - l'‖ by ring]

lemma key_real (a b t B : ℝ) (ht : 0 < t) (hb : |b| ≤ B) :
    max (a - t * b) 0 - max a 0 ≤
      -t * (if 0 ≤ a then b else 0) + 2 * t * B * (if |a| ≤ t * B then 1 else 0) := by
  rcases abs_le.mp hb with ⟨hb1, hb2⟩
  have htb1 : -(t * B) ≤ t * b := by nlinarith
  have htb2 : t * b ≤ t * B := by nlinarith
  split_ifs with h1 h2 h2
  · have := abs_max_sub_max_le_abs (a - t * b) a 0
    rw [show a - t * b - a = -(t * b) by ring, abs_neg, abs_mul, abs_of_pos ht] at this
    have := (abs_le.mp this).2
    nlinarith [abs_le.mp hb]
  · rw [abs_le] at h2; push Not at h2
    have hA : t * B < a := by
      by_contra hc; push Not at hc
      exact absurd (h2 (by linarith)) (by linarith)
    rw [max_eq_left (by linarith), max_eq_left h1]; linarith
  · have := abs_max_sub_max_le_abs (a - t * b) a 0
    rw [show a - t * b - a = -(t * b) by ring, abs_neg, abs_mul, abs_of_pos ht] at this
    have := (abs_le.mp this).2
    have : t * |b| ≤ t * B := by nlinarith
    linarith
  · push Not at h1
    rw [abs_le] at h2; push Not at h2
    have hB0 : 0 ≤ t * B := by nlinarith [abs_nonneg b]
    have hA : a < -(t * B) := by
      by_contra hc; push Not at hc
      have := h2 hc; linarith
    rw [max_eq_right (by linarith), max_eq_right h1.le]; linarith

lemma first_order (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) (hac : ν ≪ volume)
    (l : Fin m → ℝ) (hmin : ∀ l', Dfun ν μ₀ l ≤ Dfun ν μ₀ l') (v : Fin m → ℝ) :
    ∫ θ, (if Lf μ₀ l θ ≤ 1 then Lf μ₀ v θ else 0) ∂ν ≤ 0 := by
  set B := ‖v‖ * Rb μ₀ with hBdef
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (Rb_nonneg μ₀)
  set X := ∫ θ, (if Lf μ₀ l θ ≤ 1 then Lf μ₀ v θ else 0) ∂ν with hX
  have hmeasH : MeasurableSet {θ : Fin m → ℝ | Lf μ₀ l θ ≤ 1} :=
    measurableSet_le (Lf_meas μ₀ l) measurable_const
  have hXint : Integrable (fun θ => if Lf μ₀ l θ ≤ 1 then Lf μ₀ v θ else 0) ν := by
    refine int_cube hcube ((Lf_meas μ₀ v).ite hmeasH measurable_const) B fun θ hθ => ?_
    split_ifs
    · exact abs_Lf_le μ₀ v θ hθ
    · simpa using hB
  have hS : ∀ t : ℝ, MeasurableSet {θ : Fin m → ℝ | |1 - Lf μ₀ l θ| ≤ t * B} := fun t =>
    measurableSet_le ((measurable_const.sub (Lf_meas μ₀ l)).abs) measurable_const
  have hbound : ∀ t : ℝ, 0 < t → X ≤ 2 * B * ν.real {θ | |1 - Lf μ₀ l θ| ≤ t * B} := by
    intro t ht
    have hmn := hmin (l + t • v)
    unfold Dfun at hmn
    have hI2 : Integrable (fun θ => (if |1 - Lf μ₀ l θ| ≤ t * B then (1:ℝ) else 0)) ν :=
      int_cube hcube (measurable_const.ite (hS t) measurable_const) 1 fun θ _ => by
        split_ifs <;> simp
    have hpt : ∀ᵐ θ ∂ν, max (1 - Lf μ₀ (l + t • v) θ) 0 - max (1 - Lf μ₀ l θ) 0 ≤
        -t * (if Lf μ₀ l θ ≤ 1 then Lf μ₀ v θ else 0) +
          2 * t * B * (if |1 - Lf μ₀ l θ| ≤ t * B then 1 else 0) := by
      filter_upwards [hcube] with θ hθ
      have := key_real (1 - Lf μ₀ l θ) (Lf μ₀ v θ) t B ht (abs_Lf_le μ₀ v θ hθ)
      rw [Lf_add, Lf_smul]
      have e : (0 ≤ 1 - Lf μ₀ l θ) ↔ Lf μ₀ l θ ≤ 1 := by constructor <;> intro h <;> linarith
      simp only [e] at this
      convert this using 2; ring_nf
    have hint : ∫ θ, (max (1 - Lf μ₀ (l + t • v) θ) 0 - max (1 - Lf μ₀ l θ) 0) ∂ν ≤
        ∫ θ, (-t * (if Lf μ₀ l θ ≤ 1 then Lf μ₀ v θ else 0) +
          2 * t * B * (if |1 - Lf μ₀ l θ| ≤ t * B then 1 else 0)) ∂ν :=
      integral_mono_ae ((int_max μ₀ hcube _).sub (int_max μ₀ hcube _))
        ((hXint.const_mul (-t)).add (hI2.const_mul (2 * t * B))) hpt
    rw [integral_sub (int_max μ₀ hcube _) (int_max μ₀ hcube _),
      integral_add (hXint.const_mul (-t)) (hI2.const_mul (2 * t * B)),
      integral_const_mul, integral_const_mul] at hint
    have hone : ∫ θ, (if |1 - Lf μ₀ l θ| ≤ t * B then (1:ℝ) else 0) ∂ν =
        ν.real {θ | |1 - Lf μ₀ l θ| ≤ t * B} := by
      rw [← integral_indicator_one (hS t)]
      congr 1
    rw [hone] at hint
    have : t * X ≤ t * (2 * B * ν.real {θ | |1 - Lf μ₀ l θ| ≤ t * B}) := by nlinarith
    exact le_of_mul_le_mul_left this ht
  by_contra hXpos
  push Not at hXpos
  have hBpos : 0 < B := by
    rcases hB.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hbound 1 one_pos
      rw [← h] at this; linarith
  set s : ℕ → Set (Fin m → ℝ) := fun n => {θ | |1 - Lf μ₀ l θ| ≤ (1 / ((n:ℝ) + 1)) * B}
  have hanti : Antitone s := by
    intro i j hij θ hθ
    simp only [s, mem_setOf_eq] at hθ ⊢
    refine hθ.trans (mul_le_mul_of_nonneg_right ?_ hB)
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 1
  have hinter : ν (⋂ n, s n) = 0 := by
    apply measure_mono_null (t := {θ | Lf μ₀ l θ = 1})
    · intro θ hθ
      simp only [mem_iInter, s, mem_setOf_eq] at hθ
      simp only [mem_setOf_eq]
      have : |1 - Lf μ₀ l θ| ≤ 0 := by
        by_contra hc; push Not at hc
        obtain ⟨n, hn⟩ := exists_nat_gt (B / |1 - Lf μ₀ l θ|)
        have h1 := hθ n
        have : (1 / ((n:ℝ) + 1)) * B < |1 - Lf μ₀ l θ| := by
          rw [div_lt_iff₀ hc] at hn
          rw [one_div, inv_mul_lt_iff₀ (by positivity)]
          nlinarith
        linarith
      have := abs_nonpos_iff.mp this
      linarith
    · by_cases hl : l = 0
      · subst hl
        have : {θ : Fin m → ℝ | Lf μ₀ 0 θ = 1} = ∅ := by ext θ; simp [Lf_zero]
        simp [this]
      · exact level_null ν μ₀ hac hl 1
  have htend := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hS _).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter] at htend
  have hε : (0 : ENNReal) < ENNReal.ofReal (X / (4 * B)) := by
    rw [ENNReal.ofReal_pos]; positivity
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 htend) _ hε).exists
  have hreal : ν.real (s n) ≤ X / (4 * B) := by
    rw [measureReal_def]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hn)
  have := hbound (1 / ((n:ℝ) + 1)) (by positivity)
  have h4 : 2 * B * ν.real (s n) ≤ 2 * B * (X / (4 * B)) :=
    mul_le_mul_of_nonneg_left hreal (by positivity)
  have : 2 * B * (X / (4 * B)) = X / 2 := by field_simp; ring
  linarith

noncomputable def gfun (ν : Measure (Fin m → ℝ)) (μ₀ : Fin m → ℝ) (φ : (Fin m → ℝ) → ℝ)
    (v : Fin m → ℝ) : ℝ :=
  ∫ θ, φ θ * max (-Lf μ₀ v θ) 0 ∂ν

lemma gint (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) {φ : (Fin m → ℝ) → ℝ}
    (hφm : Measurable φ) (hφ0 : ∀ θ, 0 ≤ φ θ) (hφ1 : ∀ θ, φ θ ≤ 1) (v : Fin m → ℝ) :
    Integrable (fun θ => φ θ * max (-Lf μ₀ v θ) 0) ν := by
  refine int_cube hcube (hφm.mul ((Lf_meas μ₀ v).neg.max measurable_const)) (‖v‖ * Rb μ₀)
    fun θ hθ => ?_
  rw [abs_mul, abs_of_nonneg (hφ0 θ), abs_of_nonneg (le_max_right _ _)]
  have h := abs_Lf_le μ₀ v θ hθ
  rw [abs_le] at h
  have hB : 0 ≤ ‖v‖ * Rb μ₀ := mul_nonneg (norm_nonneg _) (Rb_nonneg μ₀)
  have : max (-Lf μ₀ v θ) 0 ≤ ‖v‖ * Rb μ₀ := max_le (by linarith) hB
  calc φ θ * max (-Lf μ₀ v θ) 0 ≤ 1 * max (-Lf μ₀ v θ) 0 :=
        mul_le_mul_of_nonneg_right (hφ1 θ) (le_max_right _ _)
    _ ≤ _ := by rw [one_mul]; exact this

lemma gfun_cont (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) {φ : (Fin m → ℝ) → ℝ}
    (hφm : Measurable φ) (hφ0 : ∀ θ, 0 ≤ φ θ) (hφ1 : ∀ θ, φ θ ≤ 1) :
    Continuous (gfun ν μ₀ φ) := by
  refine cont_int hcube (fun v θ => φ θ * max (-Lf μ₀ v θ) 0) (gint μ₀ hcube hφm hφ0 hφ1)
    (Rb μ₀) (Rb_nonneg μ₀) fun l l' θ hθ => ?_
  show |φ θ * max (-Lf μ₀ l θ) 0 - φ θ * max (-Lf μ₀ l' θ) 0| ≤ Rb μ₀ * ‖l - l'‖
  rw [← mul_sub, abs_mul, abs_of_nonneg (hφ0 θ)]
  have h1 := abs_max_sub_max_le_abs (-Lf μ₀ l θ) (-Lf μ₀ l' θ) 0
  have h2 := abs_Lf_le μ₀ (l - l') θ hθ
  rw [← Lf_sub] at h2
  rw [show -Lf μ₀ l θ - -Lf μ₀ l' θ = -(Lf μ₀ l θ - Lf μ₀ l' θ) by ring, abs_neg] at h1
  have h4 : 0 ≤ |max (-Lf μ₀ l θ) 0 - max (-Lf μ₀ l' θ) 0| := abs_nonneg _
  calc φ θ * |max (-Lf μ₀ l θ) 0 - max (-Lf μ₀ l' θ) 0|
        ≤ 1 * |max (-Lf μ₀ l θ) 0 - max (-Lf μ₀ l' θ) 0| := mul_le_mul_of_nonneg_right (hφ1 θ) h4
    _ ≤ Rb μ₀ * ‖l - l'‖ := by
        rw [one_mul]; linarith [show ‖l - l'‖ * Rb μ₀ = Rb μ₀ * ‖l - l'‖ by ring]

lemma gfun_le_D (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) {φ : (Fin m → ℝ) → ℝ}
    (hφm : Measurable φ) (hφ0 : ∀ θ, 0 ≤ φ θ) (hφ1 : ∀ θ, φ θ ≤ 1) (v : Fin m → ℝ) :
    gfun ν μ₀ φ v ≤ Dfun ν μ₀ v := by
  refine integral_mono (gint μ₀ hcube hφm hφ0 hφ1 v) (int_max μ₀ hcube v) fun θ => ?_
  calc φ θ * max (-Lf μ₀ v θ) 0 ≤ 1 * max (-Lf μ₀ v θ) 0 :=
        mul_le_mul_of_nonneg_right (hφ1 θ) (le_max_right _ _)
    _ ≤ max (1 - Lf μ₀ v θ) 0 := by rw [one_mul]; exact max_le_max (by linarith) le_rfl

lemma gfun_smul {φ : (Fin m → ℝ) → ℝ} (t : ℝ) (ht : 0 ≤ t) (v : Fin m → ℝ) :
    gfun ν μ₀ φ (t • v) = t * gfun ν μ₀ φ v := by
  unfold gfun
  rw [← integral_const_mul]
  congr 1; funext θ
  rw [Lf_smul, show -(t * Lf μ₀ v θ) = t * -Lf μ₀ v θ by ring,
    show max (t * -Lf μ₀ v θ) 0 = t * max (-Lf μ₀ v θ) 0 by rw [mul_max_of_nonneg _ _ ht, mul_zero]]
  ring

lemma gfun_pos (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) (hac : ν ≪ volume)
    {φ : (Fin m → ℝ) → ℝ}
    (hφm : Measurable φ) (hφ0 : ∀ θ, 0 ≤ φ θ) (hφ1 : ∀ θ, φ θ ≤ 1)
    (hpos : 0 < ∫ θ, φ θ ∂ν) (hmom : ∀ k, ∫ θ, φ θ * (θ k - μ₀ k) ∂ν = 0)
    {v : Fin m → ℝ} (hv : v ≠ 0) : 0 < gfun ν μ₀ φ v := by
  have hφa : ∀ θ, |φ θ| ≤ 1 := fun θ => by
    rw [abs_le]; constructor <;> linarith [hφ0 θ, hφ1 θ]
  have hnn : 0 ≤ gfun ν μ₀ φ v :=
    integral_nonneg fun θ => mul_nonneg (hφ0 θ) (le_max_right _ _)
  rcases hnn.lt_or_eq with h | h
  · exact h
  exfalso
  have hz1 : ∫ θ, φ θ * Lf μ₀ v θ ∂ν = 0 := int_mul_Lf μ₀ hcube hφm hφa hmom v
  have hiL : Integrable (fun θ => φ θ * Lf μ₀ v θ) ν := by
    refine int_cube hcube (hφm.mul (Lf_meas μ₀ v)) (‖v‖ * Rb μ₀) fun θ hθ => ?_
    rw [abs_mul]
    calc |φ θ| * |Lf μ₀ v θ| ≤ 1 * (‖v‖ * Rb μ₀) :=
          mul_le_mul (hφa θ) (abs_Lf_le μ₀ v θ hθ) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hrel : gfun ν μ₀ φ (-v) = ∫ θ, φ θ * Lf μ₀ v θ ∂ν + gfun ν μ₀ φ v := by
    unfold gfun
    rw [← integral_add hiL (gint μ₀ hcube hφm hφ0 hφ1 v)]
    congr 1; funext θ
    rw [Lf_neg, neg_neg]
    rcases le_total 0 (Lf μ₀ v θ) with h' | h'
    · rw [max_eq_left h', max_eq_right (by linarith)]; ring
    · rw [max_eq_right h', max_eq_left (by linarith)]; ring
  have hz2 : gfun ν μ₀ φ (-v) = 0 := by rw [hrel, hz1, ← h]; ring
  have ha1 := (integral_eq_zero_iff_of_nonneg
    (fun θ => mul_nonneg (hφ0 θ) (le_max_right _ _)) (gint μ₀ hcube hφm hφ0 hφ1 v)).1 h.symm
  have ha2 := (integral_eq_zero_iff_of_nonneg
    (fun θ => mul_nonneg (hφ0 θ) (le_max_right _ _)) (gint μ₀ hcube hφm hφ0 hφ1 (-v))).1 hz2
  have hnot : ∀ᵐ θ ∂ν, θ ∉ {θ | Lf μ₀ v θ = 0} :=
    measure_eq_zero_iff_ae_notMem.1 (level_null ν μ₀ hac hv 0)
  have hφz : φ =ᵐ[ν] 0 := by
    filter_upwards [ha1, ha2, hnot] with θ a b c
    simp only [Pi.zero_apply, Lf_neg, neg_neg] at a b ⊢
    have c' : Lf μ₀ v θ ≠ 0 := c
    rcases lt_or_gt_of_ne c' with hl | hl
    · rw [max_eq_left (by linarith)] at a
      rcases mul_eq_zero.1 a with h' | h'
      · exact h'
      · exfalso; linarith
    · rw [max_eq_left hl.le] at b
      rcases mul_eq_zero.1 b with h' | h'
      · exact h'
      · exfalso; linarith
  rw [integral_eq_zero_of_ae hφz] at hpos
  exact lt_irrefl _ hpos

lemma exists_min (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) (hac : ν ≪ volume)
    {φ : (Fin m → ℝ) → ℝ}
    (hφm : Measurable φ) (hφ0 : ∀ θ, 0 ≤ φ θ) (hφ1 : ∀ θ, φ θ ≤ 1)
    (hpos : 0 < ∫ θ, φ θ ∂ν) (hmom : ∀ k, ∫ θ, φ θ * (θ k - μ₀ k) ∂ν = 0)
    [Nonempty (Fin m)] : ∃ l, ∀ l', Dfun ν μ₀ l ≤ Dfun ν μ₀ l' := by
  obtain ⟨v0, hv0s, hv0⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).exists_isMinOn
    ⟨fun _ => (1:ℝ), by rw [mem_sphere_zero_iff_norm, pi_norm_const, norm_one]⟩
    (gfun_cont μ₀ hcube hφm hφ0 hφ1).continuousOn
  have hv0ne : v0 ≠ 0 := by
    rintro rfl; rw [mem_sphere_zero_iff_norm, norm_zero] at hv0s; exact zero_ne_one hv0s
  have hc : 0 < gfun ν μ₀ φ v0 := gfun_pos μ₀ hcube hac hφm hφ0 hφ1 hpos hmom hv0ne
  have hlow : ∀ l, gfun ν μ₀ φ v0 * ‖l‖ ≤ Dfun ν μ₀ l := by
    intro l
    by_cases hl : l = 0
    · subst hl
      rw [norm_zero, mul_zero]
      exact integral_nonneg fun θ => le_max_right _ _
    · have hn : 0 < ‖l‖ := norm_pos_iff.2 hl
      have hs : ‖l‖⁻¹ • l ∈ Metric.sphere (0 : Fin m → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h1 : gfun ν μ₀ φ v0 ≤ gfun ν μ₀ φ (‖l‖⁻¹ • l) := isMinOn_iff.1 hv0 _ hs
      have h2 : gfun ν μ₀ φ l = ‖l‖ * gfun ν μ₀ φ (‖l‖⁻¹ • l) := by
        rw [← gfun_smul μ₀ (‖l‖) (norm_nonneg _), smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      calc gfun ν μ₀ φ v0 * ‖l‖ ≤ gfun ν μ₀ φ (‖l‖⁻¹ • l) * ‖l‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = gfun ν μ₀ φ l := by rw [h2]; ring
        _ ≤ Dfun ν μ₀ l := gfun_le_D μ₀ hcube hφm hφ0 hφ1 l
  refine (Dfun_cont μ₀ hcube).exists_forall_le ?_
  exact Filter.tendsto_atTop_mono hlow (tendsto_norm_cocompact_atTop.const_mul_atTop hc)

lemma ind_bounds (H : Set (Fin m → ℝ)) (θ : Fin m → ℝ) :
    0 ≤ H.indicator (1 : (Fin m → ℝ) → ℝ) θ ∧ H.indicator (1 : (Fin m → ℝ) → ℝ) θ ≤ 1 := by
  unfold Set.indicator; split_ifs <;> norm_num

lemma momH (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) (hac : ν ≪ volume)
    (l : Fin m → ℝ) (hmin : ∀ l', Dfun ν μ₀ l ≤ Dfun ν μ₀ l') (k : Fin m) :
    ∫ θ, {θ | Lf μ₀ l θ ≤ 1}.indicator 1 θ * (θ k - μ₀ k) ∂ν = 0 := by
  have e : ∀ v, ∫ θ, (if Lf μ₀ l θ ≤ 1 then Lf μ₀ v θ else 0) ∂ν =
      ∫ θ, {θ | Lf μ₀ l θ ≤ 1}.indicator 1 θ * Lf μ₀ v θ ∂ν := by
    intro v; congr 1; funext θ
    simp only [Set.indicator_apply, mem_setOf_eq, Pi.one_apply]; split_ifs <;> simp
  have h1 := first_order μ₀ hcube hac l hmin (Pi.single k 1)
  have h2 := first_order μ₀ hcube hac l hmin (-Pi.single k 1)
  rw [e] at h1 h2
  simp only [Lf_neg, mul_neg, Lf_single, integral_neg] at h1 h2
  linarith

lemma D_eq (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) (hac : ν ≪ volume)
    (l : Fin m → ℝ) (hmin : ∀ l', Dfun ν μ₀ l ≤ Dfun ν μ₀ l') :
    Dfun ν μ₀ l = ν.real {θ | Lf μ₀ l θ ≤ 1} := by
  have hmeasH : MeasurableSet {θ : Fin m → ℝ | Lf μ₀ l θ ≤ 1} :=
    measurableSet_le (Lf_meas μ₀ l) measurable_const
  set g := {θ | Lf μ₀ l θ ≤ 1}.indicator (1 : (Fin m → ℝ) → ℝ) with hg
  have hgm : Measurable g := measurable_one.indicator hmeasH
  have hga : ∀ θ, |g θ| ≤ 1 := fun θ => by
    have := ind_bounds {θ | Lf μ₀ l θ ≤ 1} θ
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hz := int_mul_Lf μ₀ hcube hgm hga (momH μ₀ hcube hac l hmin) l
  have hgi : Integrable g ν := int_cube hcube hgm 1 fun θ _ => hga θ
  have hgL : Integrable (fun θ => g θ * Lf μ₀ l θ) ν := by
    refine int_cube hcube (hgm.mul (Lf_meas μ₀ l)) (‖l‖ * Rb μ₀) fun θ hθ => ?_
    rw [abs_mul]
    calc |g θ| * |Lf μ₀ l θ| ≤ 1 * (‖l‖ * Rb μ₀) :=
          mul_le_mul (hga θ) (abs_Lf_le μ₀ l θ hθ) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have : Dfun ν μ₀ l = ∫ θ, (g θ - g θ * Lf μ₀ l θ) ∂ν := by
    unfold Dfun; congr 1; funext θ
    simp only [hg, Set.indicator_apply, mem_setOf_eq, Pi.one_apply]
    split_ifs with h
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  rw [this, integral_sub hgi hgL, hz, sub_zero, hg, integral_indicator_one hmeasH]

lemma main_nu (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) (hac : ν ≪ volume)
    {φ : (Fin m → ℝ) → ℝ}
    (hφm : Measurable φ) (hφ0 : ∀ θ, 0 ≤ φ θ) (hφ1 : ∀ θ, φ θ ≤ 1)
    (hpos : 0 < ∫ θ, φ θ ∂ν) (hmom : ∀ k, ∫ θ, φ θ * (θ k - μ₀ k) ∂ν = 0)
    [Nonempty (Fin m)] : ∃ l : Fin m → ℝ,
      (∀ k, ∫ θ, {θ | Lf μ₀ l θ ≤ 1}.indicator 1 θ * (θ k - μ₀ k) ∂ν = 0) ∧
      ∫ θ, φ θ ∂ν ≤ ν.real {θ | Lf μ₀ l θ ≤ 1} ∧
      ∀ H' : Set (Fin m → ℝ), MeasurableSet H' →
        (∀ k, ∫ θ, H'.indicator 1 θ * (θ k - μ₀ k) ∂ν = 0) →
        ν.real H' ≤ ν.real {θ | Lf μ₀ l θ ≤ 1} := by
  obtain ⟨l, hl⟩ := exists_min μ₀ hcube hac hφm hφ0 hφ1 hpos hmom
  have hD := D_eq μ₀ hcube hac l hl
  refine ⟨l, momH μ₀ hcube hac l hl, ?_, fun H' hH' hm' => ?_⟩
  · rw [← hD]; exact weak_dual μ₀ hcube hφm hφ0 hφ1 hmom l
  · rw [← hD, ← integral_indicator_one hH']
    exact weak_dual μ₀ hcube (measurable_one.indicator hH') (fun θ => (ind_bounds H' θ).1)
      (fun θ => (ind_bounds H' θ).2) hm' l

lemma cent_iff (hcube : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : Fin m → ℝ) 1) {H : Set (Fin m → ℝ)}
    (hH : MeasurableSet H) :
    (∫ θ in H, (θ - μ₀) ∂ν = 0) ↔ ∀ k, ∫ θ, H.indicator 1 θ * (θ k - μ₀ k) ∂ν = 0 := by
  have hint : ∀ k, Integrable (fun θ : Fin m → ℝ => θ k - μ₀ k) (ν.restrict H) := fun k =>
    int_cube (ae_restrict_of_ae hcube) ((measurable_pi_apply k).sub measurable_const)
      (1 + |μ₀ k|) fun θ hθ => abs_coord_le μ₀ θ hθ k
  have hk : ∀ k, (∫ θ in H, (θ - μ₀) ∂ν) k = ∫ θ, H.indicator 1 θ * (θ k - μ₀ k) ∂ν := by
    intro k
    have he := eval_integral (μ := ν.restrict H) (f := fun θ => θ - μ₀) (fun i => hint i) k
    rw [he, ← integral_indicator hH]
    congr 1; funext θ
    by_cases h : θ ∈ H <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
  rw [funext_iff]; simp only [hk, Pi.zero_apply]

end Meas

end EIDL43

open ExplainInfoDesign EIDL43

theorem solution (m : ℕ) (hm : 1 ≤ m) (F : Measure (Fin m → ℝ))
    (hF : IsContinuousPrior (cube m) F) (P : Set (Fin m → ℝ)) (hPc : Convex ℝ P)
    (hP : P ⊆ cube m) (φ : (Fin m → ℝ) → ℝ) (hφm : Measurable φ) (hφ : ∀ θ, φ θ ∈ Icc (0 : ℝ) 1)
    (hpos : 0 < ∫ θ in P, φ θ ∂F) (μ₀ : Fin m → ℝ) (hμ₀ : ∫ θ in P, φ θ • (θ - μ₀) ∂F = 0) :
    (∃ (w : Fin m → ℝ) (c : ℝ), IsMaxCentroidHalfspace F P μ₀ w c) ∧
      ∀ (w : Fin m → ℝ) (c : ℝ), IsMaxCentroidHalfspace F P μ₀ w c →
        ∫ θ in P, φ θ ∂F ≤ F.real (P ∩ halfspace w c)  := by
  have : IsProbabilityMeasure F := hF.1.isProbability
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hcube : ∀ᵐ θ ∂(F.restrict P), θ ∈ Icc (0 : Fin m → ℝ) 1 := by
    have h0 := ae_restrict_mem₀ ((hPc.nullMeasurableSet (μ := volume)).mono_ac hF.2.1)
    filter_upwards [h0] with θ hθ using hP hθ
  have hac : F.restrict P ≪ volume :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hF.2.1
  have hφ0 : ∀ θ, 0 ≤ φ θ := fun θ => (hφ θ).1
  have hφ1 : ∀ θ, φ θ ≤ 1 := fun θ => (hφ θ).2
  have hmom : ∀ k, ∫ θ, φ θ * (θ k - μ₀ k) ∂(F.restrict P) = 0 := by
    intro k
    have hint : ∀ i, Integrable (fun θ => (φ θ • (θ - μ₀)) i) (F.restrict P) := fun i =>
      int_coord μ₀ hcube hφm (fun θ => abs_le.2 ⟨by linarith [hφ0 θ], hφ1 θ⟩) i
    have := congrFun hμ₀ k
    rw [eval_integral hint] at this
    simpa using this
  obtain ⟨l, hlmom, hlφ, hlmax⟩ := main_nu μ₀ hcube hac hφm hφ0 hφ1 hpos hmom
  have hHeq : halfspace l (1 + ∑ k, l k * μ₀ k) = {θ | Lf μ₀ l θ ≤ 1} := by
    ext θ
    simp only [halfspace, mem_setOf_eq, Lf, mul_sub, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  have hmeasHS : ∀ (w : Fin m → ℝ) (c : ℝ), MeasurableSet (halfspace w c) := fun w c => by
    unfold halfspace; exact measurableSet_le (by fun_prop) measurable_const
  have hreal : ∀ (w : Fin m → ℝ) (c : ℝ), F.real (P ∩ halfspace w c) = (F.restrict P).real (halfspace w c) :=
    fun w c => by rw [measureReal_restrict_apply (hmeasHS w c), inter_comm]
  have hint_eq : ∀ (w : Fin m → ℝ) (c : ℝ), ∫ θ in P ∩ halfspace w c, (θ - μ₀) ∂F =
      ∫ θ in halfspace w c, (θ - μ₀) ∂(F.restrict P) :=
    fun w c => by rw [Measure.restrict_restrict (hmeasHS w c), inter_comm]
  have hcent : ∀ (w : Fin m → ℝ) (c : ℝ), IsCentroidHalfspace F P μ₀ w c ↔
      0 < (F.restrict P).real (halfspace w c) ∧
        ∀ k, ∫ θ, (halfspace w c).indicator 1 θ * (θ k - μ₀ k) ∂(F.restrict P) = 0 :=
    fun w c => by
      unfold IsCentroidHalfspace; rw [hreal, hint_eq, cent_iff μ₀ hcube (hmeasHS w c)]
  have hstar : IsMaxCentroidHalfspace F P μ₀ l (1 + ∑ k, l k * μ₀ k) := by
    refine ⟨(hcent _ _).2 ⟨?_, ?_⟩, fun w' c' h' => ?_⟩
    · rw [hHeq]; linarith
    · rw [hHeq]; exact hlmom
    · rw [hreal, hreal, hHeq]
      exact hlmax _ (hmeasHS w' c') ((hcent w' c').1 h').2
  refine ⟨⟨_, _, hstar⟩, fun w c hwc => ?_⟩
  have := hwc.2 _ _ hstar.1
  rw [hreal, hreal, hHeq] at this
  rw [hreal]
  linarith

