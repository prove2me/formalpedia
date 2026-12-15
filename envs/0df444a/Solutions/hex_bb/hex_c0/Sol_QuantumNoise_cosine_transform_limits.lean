-- Prove2me | solution 1 for QuantumNoise.cosine_transform_limits
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:20:40.455718+00:00
-- url     : https://prove2.me/submissions/06afc924-7b88-4ea7-b618-80d4a7ced693

import Mathlib
import Definitions.hex_9d.hex_8a.Def_QuantumNoise_Detector
import Definitions.hex_82.hex_d6.Def_QuantumNoise_Sbar
import Definitions.hex_7f.hex_7a.Def_QuantumNoise_chiTilde
import Definitions.hex_c5.hex_fb.Def_QuantumNoise_cosPairing

open Filter Topology MeasureTheory QuantumNoise

namespace QNHelpers
variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜]

lemma state_star (ρ : 𝒜 →ₗ[ℂ] ℂ) (hρ : IsState ρ) (x : 𝒜) :
    ρ (star x) = starRingEnd ℂ (ρ x) := by
  have key : ∀ z : ℂ, ρ (star (1 + z • x) * (1 + z • x)) =
      ρ 1 + z * ρ x + starRingEnd ℂ z * ρ (star x) +
        (starRingEnd ℂ z * z) * ρ (star x * x) := by
    intro z
    have : star (1 + z • x) * (1 + z • x) =
        1 + z • x + (starRingEnd ℂ z) • star x + (starRingEnd ℂ z * z) • (star x * x) := by
      rw [star_add, star_smul, star_one]
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_smul]
      have : (star z : ℂ) = starRingEnd ℂ z := rfl
      rw [this, mul_comm z]; abel
    rw [this]; simp [map_add, map_smul, smul_eq_mul]
  have h1 := (hρ.2 (1 + (1:ℂ) • x)).1
  have h2 := (hρ.2 (1 + Complex.I • x)).1
  have h0 := (hρ.2 x).1
  rw [key, hρ.1] at h1 h2
  simp at h1 h2
  apply Complex.ext <;> simp <;> linarith

lemma corr_conj (P : StationaryDynamics 𝒜) (a b : 𝒜) (ha : star a = a) (hb : star b = b)
    (t : ℝ) : starRingEnd ℂ (P.ρ₀ (P.τ t a * b)) = P.ρ₀ (b * P.τ t a) := by
  rw [← state_star _ P.isState, star_mul, hb, ← map_star, ha]

lemma corr_shift (P : StationaryDynamics 𝒜) (a b : 𝒜) (t : ℝ) :
    P.ρ₀ (b * P.τ t a) = P.ρ₀ (P.τ (-t) b * a) := by
  rw [← P.stationary (-t) (b * P.τ t a), map_mul, ← P.τ_add, neg_add_cancel, P.τ_zero]

lemma corr_conj' (P : StationaryDynamics 𝒜) (a b : 𝒜) (ha : star a = a) (hb : star b = b)
    (t : ℝ) : starRingEnd ℂ (P.ρ₀ (b * P.τ t a)) = P.ρ₀ (P.τ t a * b) := by
  rw [← corr_conj P a b ha hb, Complex.conj_conj]


noncomputable def Kf (ω α β T u : ℝ) : ℝ :=
  ∫ t in Set.Ioc (-T/2) (T/2) ∩ Set.Ico (u - T/2) (u + T/2),
    Real.cos (ω*t+α) * Real.cos (ω*(t-u)+β)

lemma Kf_bound (ω α β T u : ℝ) (hT : 0 < T) : |Kf ω α β T u| ≤ T := by
  unfold Kf
  rw [← Real.norm_eq_abs]
  calc _ ≤ ∫ t in Set.Ioc (-T/2) (T/2) ∩ Set.Ico (u - T/2) (u + T/2), (1:ℝ) := by
        apply norm_integral_le_of_norm_le
        · exact (continuous_const.integrableOn_Icc (a := -T/2) (b := T/2)).mono_set
            (fun t ht => ⟨ht.1.1.le, ht.1.2⟩)
        · refine Filter.Eventually.of_forall fun t => ?_
          rw [norm_mul]
          exact mul_le_one₀ (by simpa using Real.abs_cos_le_one _) (norm_nonneg _)
            (by simpa using Real.abs_cos_le_one _)
    _ ≤ T := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
        have : volume.real (Set.Ioc (-T/2) (T/2) ∩ Set.Ico (u - T/2) (u + T/2)) ≤
            volume.real (Set.Ioc (-T/2) (T/2)) :=
          measureReal_mono Set.inter_subset_left (by simp)
        simp only [Real.volume_real_Ioc] at this
        refine this.trans (le_of_eq ?_)
        rw [max_eq_left (by linarith)]; ring

lemma Kf_eq (ω α β T u : ℝ) (hω : ω ≠ 0) (hu : |u| ≤ T) :
    Kf ω α β T u = (T - |u|) / 2 * Real.cos (ω*u + (α - β)) +
      (Real.sin (2*ω*(min (T/2) (u + T/2)) + (α + β - ω*u)) -
        Real.sin (2*ω*(max (-T/2) (u - T/2)) + (α + β - ω*u))) / (4*ω) := by
  have hT0 : 0 ≤ T := (abs_nonneg u).trans hu
  have hu1 := neg_abs_le u
  have hu2 := le_abs_self u
  set a := max (-T/2) (u - T/2)
  set b := min (T/2) (u + T/2)
  have hab : a ≤ b := by
    simp only [a, b, max_le_iff, le_min_iff]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hlen : b - a = T - |u| := by
    simp only [a, b]
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hset : (Set.Ioc (-T/2) (T/2) ∩ Set.Ico (u - T/2) (u + T/2) : Set ℝ) =ᵐ[volume] (Set.Ioc a b : Set ℝ) := by
    rw [ae_eq_set]
    constructor
    · apply measure_mono_null (t := {a}) _ (measure_singleton a)
      intro t ht
      simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico, a, b, max_lt_iff,
        le_min_iff, not_and, not_le] at ht
      simp only [Set.mem_singleton_iff, a]
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ht
      exact le_antisymm (not_lt.mp fun hc => by
        have hc' := max_lt_iff.mp hc; linarith [h5 ⟨hc'.1, hc'.2⟩ h2]) (max_le h1.le h3)
    · apply measure_mono_null (t := {b}) _ (measure_singleton b)
      intro t ht
      simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico, a, b, max_lt_iff,
        le_min_iff, not_and, not_lt] at ht
      simp only [Set.mem_singleton_iff, b]
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ht
      have := h5 ⟨h1, h3⟩ (by linarith)
      exact le_antisymm (le_min h3 h4) (min_le_of_right_le this)
  unfold Kf
  rw [setIntegral_congr_set hset, ← intervalIntegral.integral_of_le hab]
  have hpt : ∀ t, Real.cos (ω*t+α) * Real.cos (ω*(t-u)+β) =
      (1/2) * Real.cos (ω*u + (α - β)) + (1/2) * Real.cos (2*ω*t + (α + β - ω*u)) := by
    intro t
    have e1 : ω*u + (α - β) = (ω*t+α) - (ω*(t-u)+β) := by ring
    have e2 : 2*ω*t + (α + β - ω*u) = (ω*t+α) + (ω*(t-u)+β) := by ring
    have c1 := Real.cos_sub (ω*t+α) (ω*(t-u)+β)
    have c2 := Real.cos_add (ω*t+α) (ω*(t-u)+β)
    rw [e1, e2, c1, c2]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (by simp) (by
      apply Continuous.intervalIntegrable; fun_prop)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  have := intervalIntegral.integral_comp_mul_add (a := a) (b := b) Real.cos
    (mul_ne_zero two_ne_zero hω) (α + β - ω*u)
  rw [this, integral_cos, hlen, smul_eq_mul]
  have h2w : (2*ω)⁻¹ = 1 / (2*ω) := by rw [one_div]
  rw [h2w]
  have hw : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω
  field_simp
  linear_combination (norm := ring_nf) (2 * Real.sin (2 * ω * b + (α + β - ω * u)) - 2 * Real.sin (2 * ω * a + (α + β - ω * u))) * hw

lemma Kf_tendsto (ω α β u : ℝ) (hω : ω ≠ 0) :
    Tendsto (fun T => 2 / T * Kf ω α β T u) atTop (𝓝 (Real.cos (ω*u + (α - β)))) := by
  set c := Real.cos (ω*u + (α - β))
  have hlim : Tendsto (fun T : ℝ => (|u| + 1/|ω|) / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (|u| + 1), eventually_gt_atTop 0] with T hT hT0
  rw [Kf_eq ω α β T u hω (by linarith), Real.norm_eq_abs]
  set E := (Real.sin (2*ω*(min (T/2) (u + T/2)) + (α + β - ω*u)) -
        Real.sin (2*ω*(max (-T/2) (u - T/2)) + (α + β - ω*u))) / (4*ω)
  have hE : |E| ≤ 1 / (2 * |ω|) := by
    simp only [E, abs_div]
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have hw : 0 < |ω| := abs_pos.mpr hω
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := abs_sub _ _ |>.trans (add_le_add (Real.abs_sin_le_one
      (2*ω*(min (T/2) (u + T/2)) + (α + β - ω*u))) (Real.abs_sin_le_one
      (2*ω*(max (-T/2) (u - T/2)) + (α + β - ω*u))))
    nlinarith
  have hc : |c| ≤ 1 := Real.abs_cos_le_one _
  have eq : 2 / T * ((T - |u|) / 2 * c + E) - c = (-(|u| * c) + 2 * E) / T := by
    field_simp; ring
  rw [eq, abs_div, abs_of_pos hT0]
  apply div_le_div_of_nonneg_right _ hT0.le
  have hw : 0 < |ω| := abs_pos.mpr hω
  calc |-(|u| * c) + 2 * E| ≤ |u| * 1 + 2 * (1 / (2 * |ω|)) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_neg, abs_mul, abs_abs]; exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
        · rw [abs_mul, abs_two]; linarith
    _ = |u| + 1 / |ω| := by field_simp

lemma stepA (C : ℝ → ℂ) (hc : Continuous C) (hi : Integrable C) (ω α β T : ℝ) (hT : 0 < T) :
    (∫ t in (-T/2)..(T/2), ∫ s in (-T/2)..(T/2),
      ((Real.cos (ω*t+α) * Real.cos (ω*s+β) : ℝ) : ℂ) * C (t - s)) =
      ∫ u, ((Kf ω α β T u : ℝ) : ℂ) * C u ∧
    AEStronglyMeasurable (fun u => ((Kf ω α β T u : ℝ) : ℂ) * C u) volume := by
  set L := T/2 with hL
  have hL' : -T/2 = -L := by ring
  rw [hL']
  set S : Set (ℝ × ℝ) := {p | -L < p.1} ∩ {p | p.1 ≤ L} ∩ {p | p.2 - L ≤ p.1} ∩ {p | p.1 < p.2 + L}
    with hS
  have hSm : MeasurableSet S := by
    refine (((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)).inter
      (measurableSet_le (measurable_snd.sub measurable_const) measurable_fst)).inter
      (measurableSet_lt measurable_fst (measurable_snd.add measurable_const))
  set φ : ℝ × ℝ → ℂ := fun p =>
    ((Real.cos (ω*p.1+α) * Real.cos (ω*(p.1-p.2)+β) : ℝ) : ℂ) * C p.2 with hφ
  have φc : Continuous φ := by
    simp only [hφ]; fun_prop
  set H : ℝ → ℝ → ℂ := fun t u => S.indicator φ (t, u) with hH
  have hHint : Integrable (Function.uncurry H) (volume.prod volume) := by
    have hb : Integrable (fun p : ℝ × ℝ => (Set.Ioc (-L) L).indicator (fun _ => (1:ℝ)) p.1 *
        ‖C p.2‖) (volume.prod volume) := by
      exact Integrable.mul_prod (f := (Set.Ioc (-L) L).indicator (fun _ => (1:ℝ)))
        (g := fun u => ‖C u‖) ((integrable_indicator_iff measurableSet_Ioc).mpr
          (integrableOn_const (by simp))) hi.norm
    refine hb.mono' ((φc.aestronglyMeasurable).indicator hSm) (Eventually.of_forall fun p => ?_)
    have hup : Function.uncurry H p = S.indicator φ p := rfl
    rw [hup]
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      have hp1 : p.1 ∈ Set.Ioc (-L) L := ⟨hp.1.1.1, hp.1.1.2⟩
      rw [Set.indicator_of_mem hp1, one_mul]
      simp only [hφ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := abs_mul (Real.cos (ω*p.1+α)) (Real.cos (ω*(p.1-p.2)+β))
      rw [← this]
      have h1 : |Real.cos (ω*p.1+α) * Real.cos (ω*(p.1-p.2)+β)| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
      nlinarith [norm_nonneg (C p.2)]
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (norm_nonneg _)
  -- left side as ∫ t, ∫ u, H t u
  have hleft : (∫ t in (-L)..L, ∫ s in (-L)..L,
      ((Real.cos (ω*t+α) * Real.cos (ω*s+β) : ℝ) : ℂ) * C (t - s)) = ∫ t, ∫ u, H t u := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    congr 1; funext t
    have inner : (∫ s in (-L)..L, ((Real.cos (ω*t+α) * Real.cos (ω*s+β) : ℝ) : ℂ) * C (t - s)) =
        ∫ u in Set.Ioc (t - L) (t + L), φ (t, u) := by
      have := intervalIntegral.integral_comp_sub_left (a := -L) (b := L) (fun u => φ (t, u)) t
      simp only [hφ, sub_sub_cancel] at this
      rw [this, intervalIntegral.integral_of_le (by linarith)]
      simp only [hφ, sub_neg_eq_add]
    by_cases ht : t ∈ Set.Ioc (-L) L
    · rw [Set.indicator_of_mem ht]
      rw [inner, ← integral_indicator measurableSet_Ioc]
      congr 1; funext u
      simp only [hH, Set.indicator_apply, hS, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioc]
      congr 1
      apply propext
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨⟨ht.1, ht.2⟩, by linarith⟩, by linarith⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨by linarith, by linarith⟩
    · rw [Set.indicator_of_notMem ht]
      symm
      apply integral_eq_zero_of_ae
      refine Eventually.of_forall fun u => ?_
      simp only [hH]
      apply Set.indicator_of_notMem
      intro hm; exact ht ⟨hm.1.1.1, hm.1.1.2⟩
  have hpt : ∀ u, (∫ t, H t u) = ((Kf ω α β T u : ℝ) : ℂ) * C u := by
    intro u
    unfold Kf
    rw [← integral_indicator (measurableSet_Ioc.inter measurableSet_Ico), ← integral_complex_ofReal,
      ← integral_mul_const]
    congr 1; funext t
    simp only [hH, hφ, Set.indicator_apply, hS, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioc,
      Set.mem_Ico, ← hL]
    by_cases h : (-L < t ∧ t ≤ L) ∧ u - L ≤ t ∧ t < u + L
    · rw [if_pos ⟨⟨⟨h.1.1, h.1.2⟩, h.2.1⟩, h.2.2⟩, hL', if_pos h]
    · rw [if_neg (fun h' => h ⟨⟨h'.1.1.1, h'.1.1.2⟩, h'.1.2, h'.2⟩), hL', if_neg h]; simp
  refine ⟨?_, ?_⟩
  · rw [hleft, integral_integral_swap hHint]
    exact integral_congr_ae (Eventually.of_forall hpt)
  · have := hHint.integral_prod_right
    have e : (fun u => ((Kf ω α β T u : ℝ) : ℂ) * C u) = fun u => ∫ t, Function.uncurry H (t, u) := by
      funext u; rw [← hpt u]; rfl
    rw [e]; exact this.aestronglyMeasurable

lemma core (C : ℝ → ℂ) (hc : Continuous C) (hi : Integrable C) (ω α β : ℝ) (hω : ω ≠ 0) :
    Tendsto (fun T : ℝ => ((2 / T : ℝ) : ℂ) * ∫ t in (-T/2)..(T/2), ∫ s in (-T/2)..(T/2),
      ((Real.cos (ω*t+α) * Real.cos (ω*s+β) : ℝ) : ℂ) * C (t - s)) atTop
      (𝓝 (∫ u, ((Real.cos (ω*u + (α - β)) : ℝ) : ℂ) * C u)) := by
  have key : Tendsto (fun T : ℝ => ∫ u, ((2 / T : ℝ) : ℂ) * (((Kf ω α β T u : ℝ) : ℂ) * C u))
      atTop (𝓝 (∫ u, ((Real.cos (ω*u + (α - β)) : ℝ) : ℂ) * C u)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => 2 * ‖C u‖)
    · filter_upwards [eventually_gt_atTop 0] with T hT
      exact ((stepA C hc hi ω α β T hT).2).const_mul _
    · filter_upwards [eventually_gt_atTop 0] with T hT
      refine Eventually.of_forall fun u => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 2 / T)]
      have := Kf_bound ω α β T u hT
      have : 2 / T * |Kf ω α β T u| ≤ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hT]; linarith
      nlinarith [norm_nonneg (C u)]
    · exact hi.norm.const_mul 2
    · refine Eventually.of_forall fun u => ?_
      have h := (Complex.continuous_ofReal.tendsto _).comp (Kf_tendsto ω α β u hω)
      have h2 := h.mul_const (C u)
      refine h2.congr (fun T => ?_)
      simp only [Function.comp_apply, Complex.ofReal_mul]; ring
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [(stepA C hc hi ω α β T hT).1, integral_const_mul]

lemma corr_diff (P : StationaryDynamics 𝒜) (a b : 𝒜) (t s : ℝ) :
    P.ρ₀ (P.τ t a * P.τ s b) = P.ρ₀ (P.τ (t - s) a * b) := by
  rw [← P.stationary (-s), map_mul, ← P.τ_add, ← P.τ_add, neg_add_cancel, P.τ_zero,
    neg_add_eq_sub]

lemma lim_pair (P : StationaryDynamics 𝒜) (a b : 𝒜)
    (hc : Continuous fun u : ℝ => P.ρ₀ (P.τ u a * b))
    (hi : Integrable fun u : ℝ => P.ρ₀ (P.τ u a * b)) (ω α β : ℝ) (hω : ω ≠ 0) :
    Tendsto (fun T => cosPairing P a b ω α β T) atTop
      (𝓝 (∫ u, ((Real.cos (ω*u + (α - β)) : ℝ) : ℂ) * P.ρ₀ (P.τ u a * b))) := by
  have := core _ hc hi ω α β hω
  refine this.congr (fun T => ?_)
  unfold cosPairing
  simp_rw [corr_diff]

lemma cos_exp (x : ℝ) : ((Real.cos x : ℝ) : ℂ) =
    (Complex.exp ((x:ℂ) * Complex.I) + Complex.exp (-(x:ℂ) * Complex.I)) / 2 := by
  rw [Complex.ofReal_cos]; rfl

lemma intg_mul (k h : ℝ → ℂ) (hk : Continuous k) (hkb : ∀ u, ‖k u‖ ≤ 1)
    (hh : Continuous h) (hi : Integrable h) : Integrable fun u => k u * h u := by
  refine hi.mono (hk.mul hh).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hkb u)

lemma diag (P : StationaryDynamics 𝒜) (a : 𝒜) (ha : star a = a)
    (hc : Continuous fun u : ℝ => P.ρ₀ (P.τ u a * a))
    (hi : Integrable fun u : ℝ => P.ρ₀ (P.τ u a * a)) (ω δ : ℝ) :
    (∫ u, ((Real.cos (ω*u + (δ - δ)) : ℝ) : ℂ) * P.ρ₀ (P.τ u a * a)) = Sbar P a a ω := by
  set c : ℝ → ℂ := fun u => P.ρ₀ (P.τ u a * a) with hcdef
  have e1 : Continuous fun u : ℝ => Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I) := by fun_prop
  have e2 : Continuous fun u : ℝ => Complex.exp (-((ω * u : ℝ) : ℂ) * Complex.I) := by fun_prop
  have i1 := intg_mul _ _ e1 (fun u => by rw [Complex.norm_exp_ofReal_mul_I]) hc hi
  have i2 := intg_mul _ _ e2 (fun u => by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]) hc hi
  unfold Sbar
  have hsplit : (∫ t : ℝ, Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) *
      P.ρ₀ (P.τ t a * a + a * P.τ t a)) =
      (∫ t : ℝ, Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * c t) +
      ∫ t : ℝ, Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I) * c t := by
    have hneg : (∫ t : ℝ, Complex.exp (-((ω * t : ℝ) : ℂ) * Complex.I) * c t) =
        ∫ t : ℝ, Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * c (-t) := by
      rw [← integral_neg_eq_self]
      congr 1; funext t; congr 2; push_cast; ring
    rw [hneg, ← integral_add i1 (by
      have := i2.comp_neg
      refine this.congr (Eventually.of_forall fun t => ?_)
      simp only []; congr 2; push_cast; ring)]
    congr 1; funext t
    rw [map_add, corr_shift P a a t, mul_add]
  rw [hsplit, ← integral_add i1 i2, ← integral_const_mul]
  congr 1; funext u
  rw [sub_self, add_zero, cos_exp]
  push_cast; ring

end QNHelpers

open QNHelpers

lemma chiTilde_eq {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
    [StarModule ℂ 𝒜] (P : StationaryDynamics 𝒜) (D : Detector P) (ħ : ℝ) (ω : ℝ) :
    chiTilde P ħ D.I D.F ω = -(Complex.I / (ħ : ℂ)) * ∫ t, Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) *
      (P.ρ₀ (P.τ t D.I * D.F) - P.ρ₀ (D.F * P.τ t D.I)) := by
  unfold chiTilde
  have hIm : D.I ∈ ({D.I, D.F} : Set 𝒜) := by simp
  have hFm : D.F ∈ ({D.I, D.F} : Set 𝒜) := by simp
  set f : ℝ → ℂ := fun t => P.ρ₀ (P.τ t D.I * D.F) with hf
  set g : ℝ → ℂ := fun t => P.ρ₀ (D.F * P.τ t D.I) with hg
  have fc : Continuous f := D.continuous_corr _ hIm _ hFm
  have fi : Integrable f := D.integrable_corr _ hIm _ hFm
  have gf : g = fun t => starRingEnd ℂ (f t) := by
    funext t; simp only [hf, hg]; rw [corr_conj P _ _ D.star_I D.star_F]
  have gc : Continuous g := by rw [gf]; exact Complex.continuous_conj.comp fc
  have gi : Integrable g := by
    refine fi.mono gc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [gf]; simp
  have ec : Continuous fun t : ℝ => Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  have mulint : ∀ h : ℝ → ℂ, Continuous h → Integrable h →
      Integrable fun t : ℝ => Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * h t := by
    intro h hc hi
    refine hi.mono (ec.mul hc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set h : ℝ → ℂ := fun t => Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * (f t - g t) with hh
  have hi : Integrable h := by
    have := (mulint f fc fi).sub (mulint g gc gi)
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [hh, Pi.sub_apply]; ring
  have hchi1 : chi P ħ D.I D.F ω = (-Complex.I / (ħ : ℂ)) * ∫ t in Set.Ioi 0, h t := by
    unfold chi
    rw [← integral_const_mul]
    congr 1; funext t
    simp only [hh, hf, hg, map_sub]; ring
  have hchi2 : starRingEnd ℂ (chi P ħ D.F D.I ω) =
      (Complex.I / (ħ : ℂ)) * ∫ t in Set.Iic 0, h t := by
    unfold chi
    rw [← integral_conj]
    have : (∫ t in Set.Iic 0, h t) = ∫ t in Set.Ioi 0, h (-t) := by
      rw [integral_comp_neg_Ioi]; simp
    rw [this, ← integral_const_mul]
    congr 1; funext t
    simp only [hh, hf, hg, map_mul, map_sub, map_div₀, map_neg, Complex.conj_I,
      Complex.conj_ofReal]
    rw [corr_conj P _ _ D.star_F D.star_I, corr_conj' P _ _ D.star_F D.star_I,
      corr_shift P D.F D.I, corr_shift P D.I D.F (-t), neg_neg, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, neg_neg]
    have e : Complex.exp (((ω * t : ℝ) : ℂ) * -Complex.I) =
        Complex.exp (((ω * -t : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [e]; ring
  have : (∫ t, Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * (f t - g t)) = ∫ t, h t := rfl
  rw [this, hchi1, hchi2, ← integral_add_compl (s := Set.Iic (0:ℝ)) measurableSet_Iic hi,
    Set.compl_Iic]
  ring

theorem solution {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
    [StarModule ℂ 𝒜] (P : StationaryDynamics 𝒜) (D : Detector P) (ħ : ℝ) (hħ : 0 < ħ)
    (ω : ℝ) (hω : ω ≠ 0) (δ : ℝ) :
    Tendsto (fun T => cosPairing P D.I D.I ω δ δ T) atTop (𝓝 (Sbar P D.I D.I ω)) ∧
      Tendsto (fun T => cosPairing P D.F D.F ω 0 0 T) atTop (𝓝 (Sbar P D.F D.F ω)) ∧
      Tendsto (fun T => cosPairing P D.I D.F ω δ 0 T + cosPairing P D.F D.I ω 0 δ T) atTop
        (𝓝 (((2 * (Complex.exp ((δ : ℂ) * Complex.I) * Sbar P D.I D.F ω).re : ℝ) : ℂ))) ∧
      Tendsto (fun T => cosPairing P D.I D.F ω δ 0 T - cosPairing P D.F D.I ω 0 δ T) atTop
        (𝓝 (∫ t : ℝ, ((Real.cos (ω * t + δ) : ℝ) : ℂ) *
          P.ρ₀ (P.τ t D.I * D.F - D.F * P.τ t D.I))) ∧
      (∫ t : ℝ, ((Real.cos (ω * t + δ) : ℝ) : ℂ) * P.ρ₀ (P.τ t D.I * D.F - D.F * P.τ t D.I)) =
        Complex.I * (ħ : ℂ) *
          ((Complex.exp ((δ : ℂ) * Complex.I) * chiTilde P ħ D.I D.F ω).re : ℂ) := by
  have hIm : D.I ∈ ({D.I, D.F} : Set 𝒜) := by simp
  have hFm : D.F ∈ ({D.I, D.F} : Set 𝒜) := by simp
  have cII := D.continuous_corr _ hIm _ hIm
  have iII := D.integrable_corr _ hIm _ hIm
  have cFF := D.continuous_corr _ hFm _ hFm
  have iFF := D.integrable_corr _ hFm _ hFm
  have cIF := D.continuous_corr _ hIm _ hFm
  have iIF := D.integrable_corr _ hIm _ hFm
  have cFI := D.continuous_corr _ hFm _ hIm
  have iFI := D.integrable_corr _ hFm _ hIm
  set f : ℝ → ℂ := fun t => P.ρ₀ (P.τ t D.I * D.F) with hf
  set g : ℝ → ℂ := fun t => P.ρ₀ (D.F * P.τ t D.I) with hg
  have gf : g = fun t => starRingEnd ℂ (f t) := by
    funext t; simp only [hf, hg]; rw [corr_conj P _ _ D.star_I D.star_F]
  have gc : Continuous g := by rw [gf]; exact Complex.continuous_conj.comp cIF
  have gi : Integrable g := by
    refine iIF.mono gc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [gf]; simp
  have cosc : Continuous fun u : ℝ => ((Real.cos (ω * u + δ) : ℝ) : ℂ) := by fun_prop
  have cosb : ∀ u : ℝ, ‖((Real.cos (ω * u + δ) : ℝ) : ℂ)‖ ≤ 1 := fun u => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have if1 := intg_mul _ _ cosc cosb cIF iIF
  have ig1 := intg_mul _ _ cosc cosb gc gi
  -- limits of the two cross pairings
  have L1 : Tendsto (fun T => cosPairing P D.I D.F ω δ 0 T) atTop
      (𝓝 (∫ u, ((Real.cos (ω * u + δ) : ℝ) : ℂ) * f u)) := by
    have := lim_pair P D.I D.F cIF iIF ω δ 0 hω
    simpa only [sub_zero] using this
  have L2 : Tendsto (fun T => cosPairing P D.F D.I ω 0 δ T) atTop
      (𝓝 (∫ u, ((Real.cos (ω * u + δ) : ℝ) : ℂ) * g u)) := by
    have := lim_pair P D.F D.I cFI iFI ω 0 δ hω
    convert this using 2
    rw [← integral_neg_eq_self]
    congr 1; funext u
    simp only [hg]
    rw [corr_shift P D.I D.F (-u), neg_neg]
    congr 2
    rw [← Real.cos_neg]; congr 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := lim_pair P D.I D.I cII iII ω δ δ hω
    rwa [diag P D.I D.star_I cII iII ω δ] at this
  · have := lim_pair P D.F D.F cFF iFF ω 0 0 hω
    rwa [diag P D.F D.star_F cFF iFF ω 0] at this
  · convert L1.add L2 using 2
    rw [← integral_add if1 ig1]
    -- pointwise f + g is real
    have hre : ∀ u, f u + g u = (((f u + g u).re : ℝ) : ℂ) := by
      intro u; apply Complex.ext <;> simp [gf]
    have lhs : (∫ u, ((Real.cos (ω * u + δ) : ℝ) : ℂ) * f u + ((Real.cos (ω * u + δ) : ℝ) : ℂ) * g u)
        = ((∫ u, Real.cos (ω * u + δ) * (f u + g u).re : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      congr 1; funext u
      rw [← mul_add]
      conv_lhs => rw [hre u]
      push_cast; ring
    rw [lhs]
    congr 1
    unfold Sbar
    have ie : Integrable fun u : ℝ => Complex.exp (((ω * u + δ : ℝ) : ℂ) * Complex.I) * (f u + g u) :=
      intg_mul _ _ (by fun_prop) (fun u => by rw [Complex.norm_exp_ofReal_mul_I])
        (cIF.add gc) (iIF.add gi)
    have : 2 * (Complex.exp ((δ : ℂ) * Complex.I) *
        ((1 / 2 : ℂ) * ∫ t : ℝ, Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) *
          P.ρ₀ (P.τ t D.I * D.F + D.F * P.τ t D.I))).re =
        (∫ u : ℝ, Complex.exp (((ω * u + δ : ℝ) : ℂ) * Complex.I) * (f u + g u)).re := by
      rw [← integral_const_mul, ← integral_const_mul]
      have e : ∀ u : ℝ, Complex.exp ((δ : ℂ) * Complex.I) * ((1 / 2 : ℂ) *
          (Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I) * P.ρ₀ (P.τ u D.I * D.F + D.F * P.τ u D.I))) =
          (1/2 : ℂ) * (Complex.exp (((ω * u + δ : ℝ) : ℂ) * Complex.I) * (f u + g u)) := by
        intro u
        rw [map_add]
        have : Complex.exp (((ω * u + δ : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((δ : ℂ) * Complex.I) * Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [this]; ring
      simp_rw [e]
      rw [integral_const_mul]
      simp
    have hr := integral_re ie
    simp only [RCLike.re_to_complex] at hr
    rw [this, ← hr]
    congr 1; funext u
    conv_lhs => rw [hre u]
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp
  · convert L1.sub L2 using 2
    rw [← integral_sub if1 ig1]
    congr 1; funext u
    rw [map_sub]; ring
  · have him : ∀ u, f u - g u = (((f u - g u).im : ℝ) : ℂ) * Complex.I := by
      intro u; apply Complex.ext <;> simp [gf]
    have lhs : (∫ t : ℝ, ((Real.cos (ω * t + δ) : ℝ) : ℂ) *
        P.ρ₀ (P.τ t D.I * D.F - D.F * P.τ t D.I)) =
        ((∫ u, Real.cos (ω * u + δ) * (f u - g u).im : ℝ) : ℂ) * Complex.I := by
      rw [← integral_complex_ofReal, ← integral_mul_const]
      congr 1; funext u
      rw [map_sub]
      change _ * (f u - g u) = _
      conv_lhs => rw [him u]
      push_cast; ring
    rw [lhs, chiTilde_eq]
    have ie : Integrable fun u : ℝ => Complex.exp (((ω * u + δ : ℝ) : ℂ) * Complex.I) * (f u - g u) :=
      intg_mul _ _ (by fun_prop) (fun u => by rw [Complex.norm_exp_ofReal_mul_I])
        (cIF.sub gc) (iIF.sub gi)
    have hW : Complex.exp ((δ : ℂ) * Complex.I) * (-(Complex.I / (ħ : ℂ)) *
        ∫ t, Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) *
          (P.ρ₀ (P.τ t D.I * D.F) - P.ρ₀ (D.F * P.τ t D.I))) =
        -(Complex.I / (ħ : ℂ)) *
          ∫ u : ℝ, Complex.exp (((ω * u + δ : ℝ) : ℂ) * Complex.I) * (f u - g u) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      congr 1; funext u
      have : Complex.exp (((ω * u + δ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((δ : ℂ) * Complex.I) * Complex.exp (((ω * u : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    rw [hW]
    have hre : (-(Complex.I / (ħ : ℂ)) *
        ∫ u : ℝ, Complex.exp (((ω * u + δ : ℝ) : ℂ) * Complex.I) * (f u - g u)).re =
        (1 / ħ) * (∫ u : ℝ, Complex.exp (((ω * u + δ : ℝ) : ℂ) * Complex.I) * (f u - g u)).im := by
      have : -(Complex.I / (ħ : ℂ)) = (((-(1/ħ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
    have hm := integral_im ie
    simp only [RCLike.im_to_complex] at hm
    rw [hre, ← hm]
    have hpt : (fun u : ℝ => (Complex.exp (((ω * u + δ : ℝ) : ℂ) * Complex.I) * (f u - g u)).im) =
        fun u => Real.cos (ω * u + δ) * (f u - g u).im := by
      funext u
      conv_lhs => rw [him u]
      rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      simp
    rw [hpt]
    have hħ' : (ħ:ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
    push_cast
    field_simp
