-- Prove2me | solution 1 for StatComplexityDM.Disagreement.decoupling_unit_scale
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:31:49.02402+00:00
-- url     : https://prove2.me/submissions/96cc7506-12c8-4520-90c4-46668cbc38fe

import Mathlib
import Definitions.hex_e3.hex_39.Def_StatComplexityDM_Disagreement_Coefficient

open MeasureTheory intervalIntegral StatComplexityDM.Disagreement

lemma intA (a u : ℝ) (ha : a ≤ 1) (hu : u ≤ 1) :
    ∫ t in a..1, (if t < u then (1:ℝ) else 0) = max (u - a) 0 := by
  rw [intervalIntegral.integral_of_le ha]
  have : (fun t : ℝ => if t < u then (1:ℝ) else 0) = (Set.Iio u).indicator (fun _ => (1:ℝ)) := by
    ext t; simp [Set.indicator]
  rw [this, setIntegral_indicator measurableSet_Iio]
  have h2 : Set.Ioc a 1 ∩ Set.Iio u = Set.Ioo a u := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
  rw [h2, setIntegral_const]
  simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal', max_comm]


lemma intB (m e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (hm : m ≤ 1) :
    ∫ t in e..1, (if m < t then (t^2)⁻¹ else 0) = 1 / max m e - 1 := by
  have hb : max m e ≤ 1 := max_le hm he1
  have hb0 : 0 < max m e := lt_of_lt_of_le he (le_max_right _ _)
  rw [intervalIntegral.integral_of_le he1]
  have : (fun t : ℝ => if m < t then (t^2)⁻¹ else 0) = (Set.Ioi m).indicator (fun t => (t^2)⁻¹) := by
    ext t; simp [Set.indicator]
  rw [this, setIntegral_indicator measurableSet_Ioi]
  have h2 : Set.Ioc e 1 ∩ Set.Ioi m = Set.Ioc (max m e) 1 := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, max_lt_iff]
    tauto
  rw [h2, ← intervalIntegral.integral_of_le hb]
  set c := max m e
  have key : ∫ x in c..1, (x^2)⁻¹ = (-(1:ℝ)⁻¹) - (-c⁻¹) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => -x⁻¹)
    · intro x hx
      rw [Set.uIcc_of_le hb] at hx
      have : x ≠ 0 := by linarith [hx.1]
      have h := (hasDerivAt_inv this).neg
      simpa [Pi.neg_def] using h
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
      intro x hx
      rw [Set.uIcc_of_le hb] at hx
      have : x ≠ 0 := by linarith [hx.1]
      simpa using this
  rw [key]; ring


lemma intA_int (u a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => if t < u then (1:ℝ) else 0) volume a b := by
  have : (fun t : ℝ => if t < u then (1:ℝ) else 0) = (Set.Iio u).indicator (fun _ => (1:ℝ)) := by
    ext t; simp [Set.indicator]
  rw [this]
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun t => by by_cases h : t ∈ Set.Iio u <;> simp [Set.indicator, h])

lemma intB_int (m e : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
    IntervalIntegrable (fun s : ℝ => if m < s then (s^2)⁻¹ else 0) volume e 1 := by
  have : (fun s : ℝ => if m < s then (s^2)⁻¹ else 0) = (Set.Ioi m).indicator (fun s => (s^2)⁻¹) := by
    ext t; simp [Set.indicator]
  rw [this, intervalIntegrable_iff_integrableOn_Ioc_of_le he1]
  have h1 : IntegrableOn (fun s : ℝ => (s^2)⁻¹) (Set.Ioc e 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le he1]
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
    intro x hx
    rw [Set.uIcc_of_le he1] at hx
    have : x ≠ 0 := by linarith [hx.1]
    simpa using this
  exact h1.indicator measurableSet_Ioi


/-- pointwise AM-GM step -/
lemma pt_bound (x Δ η b h u : ℝ) (hΔ : 0 < Δ) (hη : 0 < η) (hb : 0 < b) (hx : 0 ≤ x)
    (hu : u = x ^ 2) (hh : h = max (u - Δ ^ 2) 0 / b) :
    x ≤ Δ + η / 2 * b + 1 / (2 * η) * h := by
  have hh0 : 0 ≤ h := by rw [hh]; positivity
  by_cases hxD : x ≤ Δ
  · have : 0 ≤ η / 2 * b := by positivity
    have : 0 ≤ 1 / (2 * η) * h := by positivity
    linarith
  · push_neg at hxD
    set v := x - Δ with hv
    have hv0 : 0 < v := by linarith
    have key : v ≤ η * b / 2 + v ^ 2 / (2 * η * b) := by
      rw [← sub_nonneg]
      have : η * b / 2 + v ^ 2 / (2 * η * b) - v = (η * b - v) ^ 2 / (2 * η * b) := by
        field_simp; ring
      rw [this]; positivity
    have hv2 : v ^ 2 ≤ max (u - Δ ^ 2) 0 := by
      refine le_trans ?_ (le_max_left _ _)
      rw [hu, hv]; nlinarith
    have : v ^ 2 / (2 * η * b) ≤ 1 / (2 * η) * h := by
      rw [hh]
      have : 1 / (2 * η) * (max (u - Δ ^ 2) 0 / b) = max (u - Δ ^ 2) 0 / (2 * η * b) := by
        field_simp
      rw [this]
      exact div_le_div_of_nonneg_right hv2 (by positivity)
    have : x = Δ + v := by rw [hv]; ring
    have e2 : η / 2 * b = η * b / 2 := by ring
    linarith

theorem solution {ι Act : Type*} [Fintype ι] (F : Set (Act → ℝ))
    (hF : ∀ f ∈ F, ∀ π, |f π| ≤ 1) (w : ι → ℝ) (hw : StatComplexityDM.LowerBound.IsDist w) (fz : ι → Act → ℝ)
    (hfz : ∀ i, fz i ∈ F) (πz : ι → Act) (Δ ε η : ℝ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) :
    ∑ i, w i * |fz i (πz i)|
      ≤ Δ + η * ε ^ 2 / 2
        + 1 / (2 * η) * (4 * disagreementCoeff F Δ ε w πz * Real.log (1 / ε) * Real.log (1 / Δ) + 1)
        + η / 2 * ∑ i, w i * ∑ j, w j * fz i (πz j) ^ 2 := by
  classical
  obtain ⟨hw0, hw1⟩ := hw
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := by nlinarith
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  have hΔ21 : Δ ^ 2 ≤ 1 := by nlinarith
  set θ := disagreementCoeff F Δ ε w πz with hθdef
  set x : ι → ℝ := fun i => |fz i (πz i)| with hxdef
  set m : ι → ℝ := fun i => ∑ j, w j * fz i (πz j) ^ 2 with hmdef
  have hm0 : ∀ i, 0 ≤ m i := fun i =>
    Finset.sum_nonneg (fun j _ => mul_nonneg (hw0 j) (sq_nonneg _))
  have hm1 : ∀ i, m i ≤ 1 := by
    intro i
    calc m i ≤ ∑ j, w j * 1 := Finset.sum_le_sum (fun j _ =>
          mul_le_mul_of_nonneg_left (by
            have := hF _ (hfz i) (πz j)
            rw [← sq_abs]; nlinarith [abs_nonneg (fz i (πz j))]) (hw0 j))
      _ = 1 := by simp [hw1]
  have hx0 : ∀ i, 0 ≤ x i := fun i => abs_nonneg _
  have hx1 : ∀ i, x i ≤ 1 := fun i => hF _ (hfz i) (πz i)
  have hu1 : ∀ i, x i ^ 2 ≤ 1 := fun i => by nlinarith [hx0 i, hx1 i]
  set b : ι → ℝ := fun i => max (m i) (ε ^ 2) with hbdef
  have hb0 : ∀ i, 0 < b i := fun i => lt_of_lt_of_le hε2 (le_max_right _ _)
  have hb1 : ∀ i, b i ≤ 1 := fun i => max_le (hm1 i) hε21
  set A : ι → ℝ → ℝ := fun i t => if t < x i ^ 2 then 1 else 0 with hAdef
  set B : ι → ℝ → ℝ := fun i s => if m i < s then (s ^ 2)⁻¹ else 0 with hBdef
  set c : ι → ℝ := fun i => 1 / b i - 1 with hcdef
  set J : ι → ℝ := fun i => max (x i ^ 2 - Δ ^ 2) 0 * c i with hJdef
  have hθ1 : 1 ≤ θ := le_max_right _ _
  -- distribution probability facts
  have hdp : ∀ Δ' ε' : ℝ, 0 ≤ distProb w πz (disagreeEvent F Δ' ε' w πz) ∧
      distProb w πz (disagreeEvent F Δ' ε' w πz) ≤ 1 := by
    intro Δ' ε'
    unfold distProb
    refine ⟨Finset.sum_nonneg (fun k _ => mul_nonneg (hw0 k) (by split_ifs <;> norm_num)), ?_⟩
    calc _ ≤ ∑ k, w k * 1 := Finset.sum_le_sum (fun k _ =>
          mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hw0 k))
      _ = 1 := by simp [hw1]
  have hdp_zero : ∀ Δ' ε' : ℝ, 1 ≤ Δ' →
      distProb w πz (disagreeEvent F Δ' ε' w πz) = 0 := by
    intro Δ' ε' h1
    unfold distProb
    apply Finset.sum_eq_zero
    intro k _
    have : ¬ disagreeEvent F Δ' ε' w πz (πz k) := by
      rintro ⟨f, hf, hlt, _⟩
      have := hF f hf (πz k)
      linarith
    simp [this]
  have hbdd : BddAbove {x : ℝ | ∃ Δ' ε' : ℝ, Δ ≤ Δ' ∧ ε ≤ ε' ∧
      x = Δ' ^ 2 / ε' ^ 2 * distProb w πz (disagreeEvent F Δ' ε' w πz)} := by
    refine ⟨1 / ε ^ 2, ?_⟩
    rintro _ ⟨Δ', ε', hΔ', hε', rfl⟩
    by_cases h1 : 1 ≤ Δ'
    · rw [hdp_zero Δ' ε' h1]; simp; positivity
    · push_neg at h1
      obtain ⟨d0, d1⟩ := hdp Δ' ε'
      have hε'2 : ε ^ 2 ≤ ε' ^ 2 := by nlinarith
      have hΔ'2 : Δ' ^ 2 ≤ 1 := by nlinarith
      have hq : Δ' ^ 2 / ε' ^ 2 ≤ 1 / ε ^ 2 :=
        div_le_div₀ (by norm_num) hΔ'2 hε2 hε'2
      calc Δ' ^ 2 / ε' ^ 2 * distProb w πz (disagreeEvent F Δ' ε' w πz)
          ≤ 1 / ε ^ 2 * 1 := mul_le_mul hq d1 d0 (by positivity)
        _ = 1 / ε ^ 2 := by ring
  have hθ_ge : ∀ Δ' ε' : ℝ, Δ ≤ Δ' → ε ≤ ε' →
      Δ' ^ 2 / ε' ^ 2 * distProb w πz (disagreeEvent F Δ' ε' w πz) ≤ θ := fun Δ' ε' h1 h2 =>
    le_trans (le_csSup hbdd ⟨Δ', ε', h1, h2, rfl⟩) (le_max_left _ _)
  -- sum bound
  have hsum : ∀ t s : ℝ, Δ ^ 2 ≤ t → ε ^ 2 ≤ s →
      ∑ i, w i * (if (t < x i ^ 2 ∧ m i < s) then (1:ℝ) else 0) ≤ θ * s / t := by
    intro t s ht hs
    have ht0 : 0 < t := lt_of_lt_of_le hΔ2 ht
    have hs0 : 0 < s := lt_of_lt_of_le hε2 hs
    have hD : Δ ≤ Real.sqrt t := by
      calc Δ = Real.sqrt (Δ ^ 2) := (Real.sqrt_sq hΔ.le).symm
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
    have hE : ε ≤ Real.sqrt s := by
      calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
        _ ≤ Real.sqrt s := Real.sqrt_le_sqrt hs
    have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
    have h1 : ∑ i, w i * (if (t < x i ^ 2 ∧ m i < s) then (1:ℝ) else 0) ≤
        distProb w πz (disagreeEvent F (Real.sqrt t) (Real.sqrt s) w πz) := by
      unfold distProb
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hc : t < x i ^ 2 ∧ m i < s
      · have hev : disagreeEvent F (Real.sqrt t) (Real.sqrt s) w πz (πz i) := by
          refine ⟨fz i, hfz i, ?_, ?_⟩
          · have := Real.sqrt_lt_sqrt ht0.le hc.1
            rwa [Real.sqrt_sq (hx0 i)] at this
          · unfold distExp
            rw [hss]; exact hc.2.le
        simp [hc, hev]
      · have : 0 ≤ w i * (if disagreeEvent F (Real.sqrt t) (Real.sqrt s) w πz (πz i) then (1:ℝ) else 0) :=
          mul_nonneg (hw0 i) (by split_ifs <;> norm_num)
        rw [if_neg hc, mul_zero]
        exact this
    have h2 := hθ_ge (Real.sqrt t) (Real.sqrt s) hD hE
    rw [hst, hss] at h2
    have h3 : t / s * distProb w πz (disagreeEvent F (Real.sqrt t) (Real.sqrt s) w πz) ≤ θ := h2
    have h4 : distProb w πz (disagreeEvent F (Real.sqrt t) (Real.sqrt s) w πz) ≤ θ * s / t := by
      rw [le_div_iff₀ ht0]
      have := (div_mul_eq_mul_div t s _ ▸ h3 : t * distProb w πz (disagreeEvent F (Real.sqrt t) (Real.sqrt s) w πz) / s ≤ θ)
      rw [div_le_iff₀ hs0] at this
      linarith
    exact le_trans h1 h4

  -- integral part
  have hAint : ∀ i, IntervalIntegrable (A i) volume (Δ ^ 2) 1 := fun i => intA_int _ _ _
  have hBint : ∀ i, IntervalIntegrable (B i) volume (ε ^ 2) 1 := fun i => intB_int _ _ hε2 hε21
  have hJint : ∀ i, ∫ t in Δ ^ 2..1, A i t * c i = J i := by
    intro i
    rw [intervalIntegral.integral_mul_const]
    have := intA (Δ ^ 2) (x i ^ 2) hΔ21 (hu1 i)
    simp only [hAdef]
    rw [this]
  have hBc : ∀ i, ∫ s in ε ^ 2..1, B i s = c i := by
    intro i
    exact intB (m i) (ε ^ 2) hε2 hε21 (hm1 i)
  set H : ℝ → ℝ := fun t => ∑ i, w i * (A i t * c i) with hHdef
  have hHint : IntervalIntegrable H volume (Δ ^ 2) 1 := by
    have := IntervalIntegrable.sum (Finset.univ : Finset ι) (f := fun i t => w i * (A i t * c i))
      (a := Δ ^ 2) (b := 1) (μ := volume)
      (fun i _ => ((hAint i).mul_const (c i)).const_mul (w i))
    rw [Finset.sum_fn] at this
    exact this
  have hHsum : ∑ i, w i * J i = ∫ t in Δ ^ 2..1, H t := by
    rw [hHdef]
    rw [intervalIntegral.integral_finsetSum (fun i _ => ((hAint i).mul_const (c i)).const_mul (w i))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_const_mul, hJint]
  have hHle : ∀ t ∈ Set.Icc (Δ ^ 2) 1, H t ≤ θ / t * Real.log (1 / ε ^ 2) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hΔ2 ht.1
    have hHs : H t = ∫ s in ε ^ 2..1, ∑ i, w i * (A i t * B i s) := by
      rw [intervalIntegral.integral_finsetSum
        (fun i _ => ((hBint i).const_mul (A i t)).const_mul (w i))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hBc]
    rw [hHs]
    have hfi : IntervalIntegrable (fun s => ∑ i, w i * (A i t * B i s)) volume (ε ^ 2) 1 := by
      have := IntervalIntegrable.sum (Finset.univ : Finset ι) (f := fun i s => w i * (A i t * B i s))
        (a := ε ^ 2) (b := 1) (μ := volume)
        (fun i _ => ((hBint i).const_mul (A i t)).const_mul (w i))
      rw [Finset.sum_fn] at this
      exact this
    have hgi : IntervalIntegrable (fun s : ℝ => θ / t * s⁻¹) volume (ε ^ 2) 1 := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro s hs
      rw [Set.uIcc_of_le hε21] at hs
      have : s ≠ 0 := by linarith [hs.1]
      simpa using this
    have hmono : ∫ s in ε ^ 2..1, ∑ i, w i * (A i t * B i s) ≤ ∫ s in ε ^ 2..1, θ / t * s⁻¹ := by
      apply intervalIntegral.integral_mono_on hε21 hfi hgi
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le hε2 hs.1
      have e1 : ∑ i, w i * (A i t * B i s) =
          (s ^ 2)⁻¹ * ∑ i, w i * (if (t < x i ^ 2 ∧ m i < s) then (1:ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [hAdef, hBdef]
        by_cases h1 : t < x i ^ 2 <;> by_cases h2 : m i < s <;> simp [h1, h2, mul_comm]
      rw [e1]
      have := hsum t s ht.1 hs.1
      calc (s ^ 2)⁻¹ * ∑ i, w i * (if (t < x i ^ 2 ∧ m i < s) then (1:ℝ) else 0)
          ≤ (s ^ 2)⁻¹ * (θ * s / t) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = θ / t * s⁻¹ := by field_simp
    refine le_trans hmono ?_
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε2 one_pos]
  have hlog1 : Real.log (1 / ε ^ 2) = 2 * Real.log (1 / ε) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; push_cast; ring
  have hlog2 : Real.log (1 / Δ ^ 2) = 2 * Real.log (1 / Δ) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; push_cast; ring
  have hJsum : ∑ i, w i * J i ≤ 4 * θ * Real.log (1 / ε) * Real.log (1 / Δ) := by
    rw [hHsum]
    have hgi : IntervalIntegrable (fun t : ℝ => θ * Real.log (1 / ε ^ 2) * t⁻¹) volume (Δ ^ 2) 1 := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro s hs
      rw [Set.uIcc_of_le hΔ21] at hs
      have : s ≠ 0 := by linarith [hs.1]
      simpa using this
    have hmono : ∫ t in Δ ^ 2..1, H t ≤ ∫ t in Δ ^ 2..1, θ * Real.log (1 / ε ^ 2) * t⁻¹ := by
      apply intervalIntegral.integral_mono_on hΔ21 hHint hgi
      intro t ht
      have := hHle t ht
      calc H t ≤ θ / t * Real.log (1 / ε ^ 2) := this
        _ = θ * Real.log (1 / ε ^ 2) * t⁻¹ := by ring
    refine le_trans hmono ?_
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hΔ2 one_pos, hlog1, hlog2]
    apply le_of_eq; ring
  -- pointwise
  have hpt : ∀ i, x i ≤ Δ + η / 2 * (m i + ε ^ 2) + 1 / (2 * η) * (1 + J i) := by
    intro i
    have h := pt_bound (x i) Δ η (b i) (max (x i ^ 2 - Δ ^ 2) 0 / b i) (x i ^ 2) hΔ hη (hb0 i)
      (hx0 i) rfl rfl
    have hbm : b i ≤ m i + ε ^ 2 := max_le (by linarith) (by linarith [hm0 i])
    have hmax : max (x i ^ 2 - Δ ^ 2) 0 ≤ 1 := max_le (by linarith [hu1 i]) zero_le_one
    have hmax0 : 0 ≤ max (x i ^ 2 - Δ ^ 2) 0 := le_max_right _ _
    have hh : max (x i ^ 2 - Δ ^ 2) 0 / b i = max (x i ^ 2 - Δ ^ 2) 0 + J i := by
      simp only [hJdef, hcdef]; field_simp; ring
    have hJle : max (x i ^ 2 - Δ ^ 2) 0 / b i ≤ 1 + J i := by rw [hh]; linarith
    have h1 : η / 2 * b i ≤ η / 2 * (m i + ε ^ 2) := by
      apply mul_le_mul_of_nonneg_left hbm (by positivity)
    have h2 : 1 / (2 * η) * (max (x i ^ 2 - Δ ^ 2) 0 / b i) ≤ 1 / (2 * η) * (1 + J i) :=
      mul_le_mul_of_nonneg_left hJle (by positivity)
    linarith
  calc ∑ i, w i * |fz i (πz i)| = ∑ i, w i * x i := rfl
    _ ≤ ∑ i, w i * (Δ + η / 2 * (m i + ε ^ 2) + 1 / (2 * η) * (1 + J i)) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hw0 i))
    _ = Δ * ∑ i, w i + η / 2 * (∑ i, w i * m i + ε ^ 2 * ∑ i, w i)
          + 1 / (2 * η) * (∑ i, w i + ∑ i, w i * J i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
    _ ≤ Δ + η * ε ^ 2 / 2
        + 1 / (2 * η) * (4 * θ * Real.log (1 / ε) * Real.log (1 / Δ) + 1)
        + η / 2 * ∑ i, w i * ∑ j, w j * fz i (πz j) ^ 2 := by
        rw [hw1]
        have : 1 / (2 * η) * (1 + ∑ i, w i * J i) ≤
            1 / (2 * η) * (4 * θ * Real.log (1 / ε) * Real.log (1 / Δ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have e : ∑ i, w i * ∑ j, w j * fz i (πz j) ^ 2 = ∑ i, w i * m i := rfl
        rw [e]
        nlinarith [this]
