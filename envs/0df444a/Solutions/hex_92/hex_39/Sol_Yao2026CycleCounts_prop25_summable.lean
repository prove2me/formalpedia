-- Prove2me | solution 1 for Yao2026CycleCounts.prop25_summable
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:25:16.62099+00:00
-- url     : https://prove2.me/submissions/188c39a4-4922-44ee-8611-ccf97695e1b1

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib

open Finset Filter Topology Yao2026CycleCounts

lemma Y_aInt_zero {α : ℝ} (hα1 : α < 1) : aInt α 0 = 2 ^ α / (1 - α) := by
  unfold aInt
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
  rw [integral_rpow (Or.inl (by linarith))]
  rw [Real.zero_rpow (by linarith)]
  have h2 : (1/2:ℝ)^(-α+1) = 2^α / 2 := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_add (by norm_num),
      Real.rpow_neg (by norm_num), Real.rpow_one]
    field_simp
  rw [h2]
  have : (1 - α) ≠ 0 := by linarith
  have : (-α + 1) ≠ 0 := by linarith
  field_simp
  ring

lemma Y_int {α : ℝ} (hα1 : α < 1) (w a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => u ^ (-α) * Real.cos (w * u)) MeasureTheory.volume a b := by
  apply IntervalIntegrable.mul_continuousOn
  · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  · fun_prop

lemma Y_first {α : ℝ} (hα1 : α < 1) (w δ : ℝ) (hδ : 0 < δ) :
    |∫ u in (0:ℝ)..δ, u ^ (-α) * Real.cos (w * u)| ≤ δ ^ (1 - α) / (1 - α) := by
  have h1 : ∫ u in (0:ℝ)..δ, u ^ (-α) = δ ^ (1 - α) / (1 - α) := by
    rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith)]
    rw [show -α + 1 = 1 - α by ring]; simp
  rw [← h1]
  calc |∫ u in (0:ℝ)..δ, u ^ (-α) * Real.cos (w * u)|
      ≤ ∫ u in (0:ℝ)..δ, ‖u ^ (-α) * Real.cos (w * u)‖ :=
        by rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hδ.le
    _ ≤ ∫ u in (0:ℝ)..δ, u ^ (-α) := by
        apply intervalIntegral.integral_mono_on hδ.le (Y_int hα1 w 0 δ).norm
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
        intro x hx
        have hx0 : 0 ≤ x ^ (-α) := Real.rpow_nonneg hx.1 _
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0]
        exact mul_le_of_le_one_right hx0 (Real.abs_cos_le_one _)

lemma Y_second {α : ℝ} (hα0 : 0 < α) (m : ℕ) (hm : 1 ≤ m) :
    |∫ u in (1 / (2 * (m:ℝ)))..(1/2), u ^ (-α) * Real.cos (2 * Real.pi * m * u)|
      ≤ (1 / (2 * (m:ℝ))) ^ (-α) / (2 * Real.pi * m) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  set δ : ℝ := 1 / (2 * (m:ℝ)) with hδdef
  set w : ℝ := 2 * Real.pi * m with hw
  have hw0 : 0 < w := by positivity
  have hδ : 0 < δ := by positivity
  have hδ2 : δ ≤ 1/2 := by
    rw [hδdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hpos : ∀ x ∈ Set.uIcc δ (1/2), 0 < x := by
    intro x hx; rw [Set.uIcc_of_le hδ2] at hx; linarith [hx.1]
  have hu : ∀ x ∈ Set.uIcc δ (1/2), HasDerivAt (fun x : ℝ => x ^ (-α)) (-α * x ^ (-α - 1)) x :=
    fun x hx => Real.hasDerivAt_rpow_const (Or.inl (hpos x hx).ne')
  have hv : ∀ x ∈ Set.uIcc δ (1/2), HasDerivAt (fun x : ℝ => Real.sin (w * x) / w) (Real.cos (w * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => w * x) w x := by simpa using (hasDerivAt_id x).const_mul w
    have h2 := (Real.hasDerivAt_sin (w * x)).comp x h1
    have h3 : HasDerivAt (fun x : ℝ => Real.sin (w * x) / w) (Real.cos (w * x) * w / w) x :=
      h2.div_const w
    rwa [mul_div_cancel_right₀ _ hw0.ne'] at h3
  have hu'c : ContinuousOn (fun x : ℝ => -α * x ^ (-α - 1)) (Set.uIcc δ (1/2)) := by
    apply ContinuousOn.mul continuousOn_const
    intro x hx
    exact (Real.continuousAt_rpow_const x _ (Or.inl (hpos x hx).ne')).continuousWithinAt
  have hu' : IntervalIntegrable (fun x : ℝ => -α * x ^ (-α - 1)) MeasureTheory.volume δ (1/2) :=
    hu'c.intervalIntegrable
  have hv' : IntervalIntegrable (fun x : ℝ => Real.cos (w * x)) MeasureTheory.volume δ (1/2) :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (w * x))).intervalIntegrable _ _
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have s1 : Real.sin (w * (1/2)) = 0 := by
    rw [hw, show 2 * Real.pi * (m:ℝ) * (1/2) = m * Real.pi by ring]; exact Real.sin_nat_mul_pi m
  have s2 : Real.sin (w * δ) = 0 := by
    rw [hw, hδdef, show 2 * Real.pi * (m:ℝ) * (1 / (2 * (m:ℝ))) = Real.pi by field_simp]
    exact Real.sin_pi
  simp only [s1, s2, zero_div, mul_zero, sub_zero, zero_sub] at key
  rw [key, abs_neg]
  have hI : ∫ x in δ..(1/2), α * x ^ (-α - 1) / w = (δ ^ (-α) - (1/2:ℝ) ^ (-α)) / w := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by linarith, fun h => (hpos 0 h).false⟩)]
    rw [show -α - 1 + 1 = -α by ring]
    field_simp
    ring
  calc |∫ x in δ..(1/2), -α * x ^ (-α - 1) * (Real.sin (w * x) / w)|
      ≤ ∫ x in δ..(1/2), ‖-α * x ^ (-α - 1) * (Real.sin (w * x) / w)‖ :=
        by rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hδ2
    _ ≤ ∫ x in δ..(1/2), α * x ^ (-α - 1) / w := by
        apply intervalIntegral.integral_mono_on hδ2
        · apply IntervalIntegrable.norm
          apply hu'.mul_continuousOn
          fun_prop
        · have := (hu'.neg).div_const w
          convert this using 2
          simp
        intro x hx
        have hx0 : 0 < x := by linarith [hx.1]
        have hp : 0 ≤ x ^ (-α - 1) := Real.rpow_nonneg hx0.le _
        rw [norm_mul, norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_neg, abs_of_pos hα0, abs_of_nonneg hp, abs_of_pos hw0, mul_div_assoc]
        have h1 : |Real.sin (w * x)| / w ≤ 1 / w :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hw0.le
        calc α * x ^ (-α - 1) * (|Real.sin (w * x)| / w) ≤ α * x ^ (-α - 1) * (1 / w) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring
    _ = (δ ^ (-α) - (1/2:ℝ) ^ (-α)) / w := hI
    _ ≤ δ ^ (-α) / w := by
        apply div_le_div_of_nonneg_right _ hw0.le
        have : 0 ≤ (1/2:ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) _
        linarith

lemma Y_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) (hm : 1 ≤ m) :
    |aInt α m| ≤ 2 * (1 / (1 - α) + 1) * (m:ℝ) ^ (α - 1) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h1α : 0 < 1 - α := by linarith
  have hδ : (0:ℝ) < 1 / (2 * (m:ℝ)) := by positivity
  unfold aInt
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Y_int hα1 (2 * Real.pi * m) 0 (1 / (2 * (m:ℝ)))) (Y_int hα1 (2 * Real.pi * m) _ (1/2))]
  have b1 := Y_first hα1 (2 * Real.pi * m) _ hδ
  have b2 := Y_second hα0 m hm
  have e1 : (1 / (2 * (m:ℝ))) ^ (1 - α) ≤ (m:ℝ) ^ (α - 1) := by
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      show -(1 - α) = α - 1 by ring]
    exact Real.rpow_le_rpow_of_nonpos hm0 (by linarith) (by linarith)
  have e2 : (1 / (2 * (m:ℝ))) ^ (-α) / (2 * Real.pi * m) ≤ (m:ℝ) ^ (α - 1) := by
    rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      Real.mul_rpow (by norm_num) hm0.le, Real.rpow_sub_one hm0.ne']
    have h2 : (2:ℝ) ^ α ≤ 2 := by
      calc (2:ℝ) ^ α ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
        _ = 2 := Real.rpow_one 2
    have hmα : 0 ≤ (m:ℝ) ^ α := Real.rpow_nonneg hm0.le _
    have hpi : (1:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    rw [div_le_div_iff₀ (by positivity) hm0]
    calc (2:ℝ) ^ α * (m:ℝ) ^ α * m ≤ 2 * (m:ℝ) ^ α * m := by gcongr
      _ = (m:ℝ) ^ α * (2 * 1 * m) := by ring
      _ ≤ (m:ℝ) ^ α * (2 * Real.pi * m) := by gcongr
  have hmp : 0 ≤ (m:ℝ) ^ (α - 1) := Real.rpow_nonneg hm0.le _
  have b1' : |∫ u in (0:ℝ)..(1 / (2 * (m:ℝ))), u ^ (-α) * Real.cos (2 * Real.pi * m * u)|
      ≤ (m:ℝ) ^ (α - 1) / (1 - α) := b1.trans (div_le_div_of_nonneg_right e1 h1α.le)
  have b2' := b2.trans e2
  rw [abs_mul, abs_two]
  have := abs_add_le (∫ u in (0:ℝ)..(1 / (2 * (m:ℝ))), u ^ (-α) * Real.cos (2 * Real.pi * m * u))
    (∫ u in (1 / (2 * (m:ℝ)))..(1/2), u ^ (-α) * Real.cos (2 * Real.pi * m * u))
  have e3 : 2 * (1 / (1 - α) + 1) * (m:ℝ) ^ (α - 1)
      = 2 * ((m:ℝ) ^ (α - 1) / (1 - α) + (m:ℝ) ^ (α - 1)) := by ring
  rw [e3]
  linarith

lemma Y_pos {α : ℝ} (hα1 : α < 1) (m : ℕ) (hm : 1 ≤ m) (σ : ℝ) (hσ : |σ| = 1) :
    0 < (∫ u in (0:ℝ)..(1/2), u ^ (-α)) + σ * ∫ u in (0:ℝ)..(1/2), u ^ (-α) * Real.cos (2 * Real.pi * m * u) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hσ1 : -1 ≤ σ ∧ σ ≤ 1 := abs_le.1 hσ.le
  set w : ℝ := 2 * Real.pi * m with hw
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => u ^ (-α) * (1 + σ * Real.cos (w * u)))
      MeasureTheory.volume a b := by
    intro a b
    apply IntervalIntegrable.mul_continuousOn
    · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    · fun_prop
  have heq : (∫ u in (0:ℝ)..(1/2), u ^ (-α)) + σ * ∫ u in (0:ℝ)..(1/2), u ^ (-α) * Real.cos (w * u)
      = ∫ u in (0:ℝ)..(1/2), u ^ (-α) * (1 + σ * Real.cos (w * u)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)) ((Y_int hα1 w 0 (1/2)).const_mul σ)]
    congr 1; ext u; ring
  rw [heq]
  set δ : ℝ := 1 / (4 * (m:ℝ)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ2 : δ ≤ 1/2 := by
    rw [hδdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 δ) (hI δ (1/2))]
  have hnn : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ (-α) * (1 + σ * Real.cos (w * u)) := by
    intro u hu
    apply mul_nonneg (Real.rpow_nonneg hu _)
    have := Real.neg_one_le_cos (w * u)
    have := Real.cos_le_one (w * u)
    nlinarith
  have p2 : 0 ≤ ∫ u in δ..(1/2), u ^ (-α) * (1 + σ * Real.cos (w * u)) :=
    intervalIntegral.integral_nonneg hδ2 (fun u hu => hnn u (by linarith [hu.1]))
  have p1 : 0 < ∫ u in (0:ℝ)..δ, u ^ (-α) * (1 + σ * Real.cos (w * u)) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hI 0 δ) _ hδ
    intro u hu
    apply mul_pos (Real.rpow_pos_of_pos hu.1 _)
    have hw0 : 0 < w := by positivity
    have hwu : w * u < Real.pi / 2 := by
      have : w * u < w * δ := mul_lt_mul_of_pos_left hu.2 hw0
      have e : w * δ = Real.pi / 2 := by rw [hw, hδdef]; field_simp; ring
      linarith
    have c1 : 0 < Real.cos (w * u) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hw0 hu.1, Real.pi_pos], hwu⟩
    have c2 : Real.cos (w * u) < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hwu.le (mul_pos hw0 hu.1)
    nlinarith
  linarith

lemma Y_a0 {α : ℝ} : aInt α 0 = 2 * ∫ u in (0:ℝ)..(1/2), u ^ (-α) := by
  simp [aInt]

lemma Y_strict {α : ℝ} (hα1 : α < 1) (m : ℕ) (hm : 1 ≤ m) : |aInt α m| < aInt α 0 := by
  have h1 := Y_pos hα1 m hm 1 (by simp)
  have h2 := Y_pos hα1 m hm (-1) (by simp)
  rw [Y_a0, abs_lt]
  unfold aInt
  constructor <;> linarith

lemma Y_a0_pos {α : ℝ} (hα1 : α < 1) : 0 < aInt α 0 := by
  rw [Y_aInt_zero hα1]
  have : 0 < 1 - α := by linarith
  positivity

lemma Y_r {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ m : ℕ, 1 ≤ m → |aInt α m| ≤ r * aInt α 0 := by
  have ha0 := Y_a0_pos hα1
  -- tail
  have htend : Tendsto (fun m : ℕ => 2 * (1 / (1 - α) + 1) * (m:ℝ) ^ (α - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (m:ℝ) ^ (-(1 - α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).comp tendsto_natCast_atTop_atTop
    have h2 := h1.const_mul (2 * (1 / (1 - α) + 1))
    simp only [mul_zero] at h2
    refine h2.congr (fun m => ?_)
    rw [show -(1 - α) = α - 1 by ring]
  have hev : ∀ᶠ m : ℕ in atTop, 2 * (1 / (1 - α) + 1) * (m:ℝ) ^ (α - 1) < aInt α 0 / 2 :=
    htend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 hev
  have hfin : ∀ M : ℕ, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ m : ℕ, 1 ≤ m → m < M → |aInt α m| ≤ r * aInt α 0 := by
    intro M
    induction M with
    | zero => exact ⟨0, le_rfl, by norm_num, fun m _ h => absurd h (by omega)⟩
    | succ M ih =>
      obtain ⟨r, hr0, hr1, hr⟩ := ih
      rcases Nat.eq_zero_or_pos M with hM | hM
      · exact ⟨0, le_rfl, by norm_num, fun m h1 h => absurd h (by omega)⟩
      refine ⟨max r (|aInt α M| / aInt α 0), le_max_of_le_left hr0, max_lt hr1 ?_, ?_⟩
      · rw [div_lt_one ha0]; exact Y_strict hα1 M hM
      · intro m hm1 hm
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | h
        · exact (hr m hm1 h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha0.le)
        · subst h
          calc |aInt α m| = |aInt α m| / aInt α 0 * aInt α 0 := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) ha0.le
  obtain ⟨r, hr0, hr1, hr⟩ := hfin M0
  refine ⟨max r (1/2), le_max_of_le_left hr0, max_lt hr1 (by norm_num), ?_⟩
  intro m hm1
  rcases lt_or_ge m M0 with h | h
  · exact (hr m hm1 h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha0.le)
  · have := hM0 m h
    have := Y_bound hα0 hα1 m hm1
    calc |aInt α m| ≤ 1/2 * aInt α 0 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) ha0.le

lemma Y_T {α : ℝ} (hα0 : 0 < α) (hα : α < 2 / 3) :
    ∃ G r : ℝ, 0 ≤ G ∧ 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, 3 ≤ k →
      |∑' m : ℕ, aInt α (m + 1) ^ k| ≤ G * (r * aInt α 0) ^ (k - 3) := by
  have hα1 : α < 1 := by linarith
  have ha0 := Y_a0_pos hα1
  obtain ⟨r, hr0, hr1, hr⟩ := Y_r hα0 hα1
  set K : ℝ := 2 * (1 / (1 - α) + 1) with hK
  have hK0 : 0 ≤ K := by
    have : 0 < 1 - α := by linarith
    positivity
  have hsum : Summable (fun m : ℕ => K ^ 3 * ((m + 1 : ℕ) : ℝ) ^ (3 * (α - 1))) := by
    apply Summable.mul_left
    exact (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  have hg : ∀ m : ℕ, |aInt α (m + 1)| ^ 3 ≤ K ^ 3 * ((m + 1 : ℕ) : ℝ) ^ (3 * (α - 1)) := by
    intro m
    have hb := Y_bound hα0 hα1 (m + 1) (by omega)
    have hp : (0:ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    calc |aInt α (m + 1)| ^ 3 ≤ (K * ((m + 1 : ℕ) : ℝ) ^ (α - 1)) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) hb 3
      _ = K ^ 3 * ((m + 1 : ℕ) : ℝ) ^ (3 * (α - 1)) := by
          rw [mul_pow, ← Real.rpow_natCast (((m + 1 : ℕ) : ℝ) ^ (α - 1)) 3, ← Real.rpow_mul hp.le]
          congr 2; push_cast; ring
  refine ⟨∑' m : ℕ, K ^ 3 * ((m + 1 : ℕ) : ℝ) ^ (3 * (α - 1)), r, ?_, hr0, hr1, ?_⟩
  · exact tsum_nonneg (fun m => (pow_nonneg (abs_nonneg _) 3).trans (hg m))
  intro k hk
  rw [← Real.norm_eq_abs]
  have hra : 0 ≤ r * aInt α 0 := mul_nonneg hr0 ha0.le
  apply tsum_of_norm_bounded (hsum.hasSum.mul_right ((r * aInt α 0) ^ (k - 3)))
  intro m
  rw [Real.norm_eq_abs, abs_pow]
  have : |aInt α (m + 1)| ^ k = |aInt α (m + 1)| ^ 3 * |aInt α (m + 1)| ^ (k - 3) := by
    rw [← pow_add]; congr 1; omega
  rw [this]
  apply mul_le_mul (hg m) (pow_le_pow_left₀ (abs_nonneg _) (hr (m + 1) (by omega)) _)
    (by positivity) ((pow_nonneg (abs_nonneg _) 3).trans (hg m))

lemma Y_ratio {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα : α < 2 / 3) :
    ∃ (D r : ℝ) (E : ℕ → ℝ), 0 ≤ D ∧ 0 ≤ r ∧ r < 1 ∧ ∀ k : ℕ, 3 ≤ k →
      gammaK c α k = lam c α ^ k / (2 * k) * (1 + E k) ∧ |E k| ≤ D * r ^ (k - 3) := by
  have hα1 : α < 1 := by linarith
  have ha0 := Y_a0_pos hα1
  obtain ⟨G, r, hG, hr0, hr1, hT⟩ := Y_T hα0 hα
  refine ⟨2 * G / aInt α 0 ^ 3, r, fun k => 2 * (∑' m : ℕ, aInt α (m + 1) ^ k) / aInt α 0 ^ k,
    by positivity, hr0, hr1, ?_⟩
  intro k hk
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlam : lam c α = c * aInt α 0 := by
    rw [Y_aInt_zero hα1]; unfold lam; ring
  constructor
  · unfold gammaK
    rw [hlam, mul_pow]
    field_simp
  · rw [abs_div, abs_mul, abs_two, abs_of_pos (pow_pos ha0 k)]
    rw [div_le_iff₀ (pow_pos ha0 k)]
    have h := hT k hk
    have e : aInt α 0 ^ k = aInt α 0 ^ 3 * aInt α 0 ^ (k - 3) := by
      rw [← pow_add]; congr 1; omega
    calc 2 * |∑' m : ℕ, aInt α (m + 1) ^ k| ≤ 2 * (G * (r * aInt α 0) ^ (k - 3)) := by linarith
      _ = 2 * G / aInt α 0 ^ 3 * r ^ (k - 3) * aInt α 0 ^ k := by
          rw [e, mul_pow]; field_simp

theorem solution {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα : α < 2 / 3) :
    Summable (fun k : ℕ => gammaK c α (k + 3)) ↔ lam c α < 1 := by
  obtain ⟨D, r, E, hD, hr0, hr1, hE⟩ := Y_ratio hc hα0 hα
  have hlam : 0 < lam c α := by
    unfold lam
    have : 0 < 1 - α := by linarith
    positivity
  constructor
  · intro hs
    by_contra hlt
    have hl1 : 1 ≤ lam c α := not_lt.1 hlt
    have h1 : Tendsto (fun k : ℕ => D * r ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul D
    have hev : ∀ᶠ k : ℕ in atTop, D * r ^ k < 1 / 2 := h1.eventually (gt_mem_nhds (by norm_num))
    have hs2 : Summable (fun k : ℕ => 1 / 4 * (1 / ((k + 3 : ℕ) : ℝ))) := by
      apply Summable.of_norm_bounded_eventually_nat hs
      filter_upwards [hev] with k hk
      have hk3 : (0:ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
      obtain ⟨e1, e2⟩ := hE (k + 3) (by omega)
      rw [Nat.add_sub_cancel] at e2
      have hEk : -(1/2) ≤ E (k + 3) := by
        have := (abs_le.1 e2).1
        linarith
      have hp : 1 ≤ lam c α ^ (k + 3) := one_le_pow₀ hl1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), e1]
      calc 1 / 4 * (1 / ((k + 3 : ℕ) : ℝ)) = 1 / (2 * ((k + 3 : ℕ) : ℝ)) * (1 / 2) := by
            field_simp; ring
        _ ≤ lam c α ^ (k + 3) / (2 * ((k + 3 : ℕ) : ℝ)) * (1 + E (k + 3)) := by
            apply mul_le_mul _ (by linarith) (by norm_num) (by positivity)
            exact div_le_div_of_nonneg_right hp (by positivity)
    have hs3 : Summable (fun k : ℕ => 1 / ((k + 3 : ℕ) : ℝ)) :=
      (summable_mul_left_iff (by norm_num : (1/4:ℝ) ≠ 0)).1 hs2
    have hs4 := (summable_nat_add_iff 3 (f := fun k : ℕ => 1 / (k : ℝ))).1 hs3
    exact Real.not_summable_one_div_natCast hs4
  · intro hl1
    have hg : Summable (fun k : ℕ => (1 + D) * lam c α ^ 3 * lam c α ^ k) :=
      (summable_geometric_of_lt_one hlam.le hl1).mul_left _
    apply Summable.of_norm_bounded hg
    intro k
    have hk3 : (0:ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
    have hk1 : (1:ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 3)
    obtain ⟨e1, e2⟩ := hE (k + 3) (by omega)
    rw [Nat.add_sub_cancel] at e2
    have hrk : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1.le
    have hEk : |1 + E (k + 3)| ≤ 1 + D := by
      calc |1 + E (k + 3)| ≤ |1| + |E (k + 3)| := abs_add_le _ _
        _ ≤ 1 + D * r ^ k := by rw [abs_one]; linarith
        _ ≤ 1 + D := by nlinarith
    have hp : 0 < lam c α ^ (k + 3) := pow_pos hlam _
    rw [Real.norm_eq_abs, e1, abs_mul, abs_of_nonneg (by positivity)]
    calc lam c α ^ (k + 3) / (2 * ((k + 3 : ℕ) : ℝ)) * |1 + E (k + 3)|
        ≤ lam c α ^ (k + 3) * (1 + D) := by
          apply mul_le_mul _ hEk (abs_nonneg _) hp.le
          rw [div_le_iff₀ (by positivity)]
          nlinarith
      _ = (1 + D) * lam c α ^ 3 * lam c α ^ k := by ring
