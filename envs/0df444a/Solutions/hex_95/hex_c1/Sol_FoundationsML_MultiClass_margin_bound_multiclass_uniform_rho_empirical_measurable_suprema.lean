-- Prove2me | solution 1 for FoundationsML.MultiClass.margin_bound_multiclass_uniform_rho_empirical_measurable_suprema
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:56.91496+00:00
-- url     : https://prove2.me/submissions/4ae427f4-db55-4e49-97e4-662183868125

import Mathlib
import Definitions.hex_5a.hex_e4.Def_FoundationsML_MultiClass_GeneralizationError_v2
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2
import Theorems.hex_a9.hex_c1.Thm_FoundationsML_MultiClass_margin_loss_rademacher_le_proj1
import Theorems.hex_8f.hex_1d.Thm_FoundationsML_MultiClass_rademacher_bound_empirical_measurable_suprema

open MeasureTheory FoundationsML.MultiClass

namespace UniRho

lemma mlf_mem (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) : MarginLossFunction ρ t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold MarginLossFunction
  split_ifs with h1 h2
  · exact ⟨by norm_num, le_rfl⟩
  · constructor
    · have : t / ρ ≤ 1 := (div_le_one hρ).2 h2
      linarith
    · have : 0 < t / ρ := div_pos (lt_of_not_ge h1) hρ
      linarith
  · exact ⟨le_rfl, by norm_num⟩

lemma mlf_lip (ρ : ℝ) (hρ : 0 < ρ) (s t : ℝ) :
    |MarginLossFunction ρ s - MarginLossFunction ρ t| ≤ (1 / ρ) * |s - t| := by
  -- Φρ = clamp(1 - x/ρ, 0, 1)
  have key : ∀ x, MarginLossFunction ρ x = max 0 (min 1 (1 - x / ρ)) := by
    intro x
    unfold MarginLossFunction
    split_ifs with h1 h2
    · have : x / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hρ.le
      rw [min_eq_left (by linarith)]
      simp
    · have h3 : x / ρ ≤ 1 := (div_le_one hρ).2 h2
      have h4 : 0 < x / ρ := div_pos (lt_of_not_ge h1) hρ
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · have h3 : 1 < x / ρ := (one_lt_div hρ).2 (lt_of_not_ge h2)
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  rw [key, key]
  have h1 : |max 0 (min 1 (1 - s / ρ)) - max 0 (min 1 (1 - t / ρ))| ≤
      |(1 - s / ρ) - (1 - t / ρ)| := by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := abs_min_sub_min_le_max (1:ℝ) (1 - s / ρ) 1 (1 - t / ρ)
    simpa using this
  calc _ ≤ |(1 - s / ρ) - (1 - t / ρ)| := h1
    _ = (1 / ρ) * |s - t| := by
      rw [show (1 - s / ρ) - (1 - t / ρ) = (t - s) / ρ by ring, abs_div, abs_of_pos hρ,
        abs_sub_comm]
      ring

lemma mlf_measurable (ρ : ℝ) (hρ : 0 < ρ) : Measurable (MarginLossFunction ρ) := by
  have : LipschitzWith (Real.toNNReal (1 / ρ)) (MarginLossFunction ρ) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact mlf_lip ρ hρ s t
  exact this.continuous.measurable

/-- sSup over a finite nonempty set of labels, compared for two score functions. -/
lemma sSup_image_sub_le {k : ℕ} (s : Set (Fin k)) (hs : s.Nonempty) (g g' : Fin k → ℝ) (d : ℝ)
    (h : ∀ y ∈ s, |g y - g' y| ≤ d) :
    |sSup (g '' s) - sSup (g' '' s)| ≤ d := by
  have hf : s.Finite := s.toFinite
  have hb : ∀ g : Fin k → ℝ, BddAbove (g '' s) := fun g => (hf.image g).bddAbove
  have hne : ∀ g : Fin k → ℝ, (g '' s).Nonempty := fun g => hs.image g
  have one : ∀ g g' : Fin k → ℝ, (∀ y ∈ s, |g y - g' y| ≤ d) →
      sSup (g '' s) ≤ sSup (g' '' s) + d := by
    intro g g' h
    refine csSup_le (hne g) ?_
    rintro _ ⟨y, hy, rfl⟩
    have := le_csSup (hb g') ⟨y, hy, rfl⟩
    have := (abs_le.1 (h y hy)).2
    linarith
  rw [abs_le]
  constructor
  · have := one g' g (fun y hy => by rw [abs_sub_comm]; exact h y hy)
    linarith
  · have := one g g' h
    linarith

lemma margin_sub_le {X : Type*} {k : ℕ} (hk : 2 ≤ k) (h h' : X × Fin k → ℝ) (x : X) (y : Fin k)
    (d : ℝ) (hd : ∀ y', |h (x, y') - h' (x, y')| ≤ d) :
    |MarginFunction h x y - MarginFunction h' x y| ≤ 2 * d := by
  unfold MarginFunction
  have hs : ({y' : Fin k | y' ≠ y} : Set (Fin k)).Nonempty := by
    by_cases hy : (y : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
  have := sSup_image_sub_le {y' : Fin k | y' ≠ y} hs (fun y' => h (x, y')) (fun y' => h' (x, y')) d
    (fun y' _ => hd y')
  have h2 := hd y
  calc _ = |(h (x, y) - h' (x, y)) - (sSup ((fun y' => h (x, y')) '' {y' | y' ≠ y}) -
        sSup ((fun y' => h' (x, y')) '' {y' | y' ≠ y}))| := by ring_nf
    _ ≤ |h (x, y) - h' (x, y)| + |sSup ((fun y' => h (x, y')) '' {y' | y' ≠ y}) -
        sSup ((fun y' => h' (x, y')) '' {y' | y' ≠ y})| := abs_sub _ _
    _ ≤ 2 * d := by linarith

/-- measurability of `x ↦ ρ_h(x, f x)` from measurability of the sections. -/
lemma margin_measurable {X : Type*} [MeasurableSpace X] {k : ℕ} (g : X → Fin k → ℝ)
    (hg : ∀ y, Measurable fun x => g x y) (f : X → Fin k) (hf : Measurable f) :
    Measurable fun x => MarginFunction (fun q : X × Fin k => g q.1 q.2) x (f x) := by
  have hsec : ∀ y : Fin k, Measurable fun x =>
      MarginFunction (fun q : X × Fin k => g q.1 q.2) x y := by
    intro y
    unfold MarginFunction
    refine (hg y).sub ?_
    have : (fun x => sSup ((fun y' => g x y') '' {y' : Fin k | y' ≠ y})) =
        fun x => ⨆ y' : {y' : Fin k | y' ≠ y}, g x y' := by
      funext x; rw [sSup_image']
    simp only [this]
    exact Measurable.iSup fun y' => hg y'
  have hu : Measurable (Function.uncurry fun x y =>
      MarginFunction (fun q : X × Fin k => g q.1 q.2) x y) :=
    measurable_from_prod_countable_left (fun y => hsec y)
  exact hu.comp (measurable_id.prodMk hf)


lemma risk_le_integral {X : Type*} [MeasurableSpace X] {k : ℕ} (D : Measure X) [IsProbabilityMeasure D] (ρ : ℝ) (hρ : 0 < ρ)
    (f : X → Fin k) (h : X × Fin k → ℝ)
    (hmeas : Measurable fun x => MarginFunction h x (f x)) :
    GeneralizationError D f h ≤ ∫ x, MarginLossFunction ρ (MarginFunction h x (f x)) ∂D := by
  unfold GeneralizationError
  have hs : MeasurableSet {x | MarginFunction h x (f x) ≤ 0} :=
    measurableSet_le hmeas measurable_const
  rw [show (D {x | MarginFunction h x (f x) ≤ 0}).toReal = D.real {x | MarginFunction h x (f x) ≤ 0}
    from rfl, ← integral_indicator_one hs]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator hs)
  · exact Integrable.of_mem_Icc 0 1 ((mlf_measurable ρ hρ).comp hmeas).aemeasurable
      (ae_of_all _ fun x => mlf_mem ρ hρ _)
  · intro x
    by_cases hx : x ∈ {x | MarginFunction h x (f x) ≤ 0}
    · rw [Set.indicator_of_mem hx]
      have hx' : MarginFunction h x (f x) ≤ 0 := hx
      simp [MarginLossFunction, hx']
    · rw [Set.indicator_of_notMem hx]
      exact (mlf_mem ρ hρ _).1


lemma sgn_sum_zero {m : ℕ} (i : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) = 0 := by
  have h : ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) =
      ∑ σ : Fin m → Bool, (if (fun j => !σ j) i then (1 : ℝ) else -1) :=
    (Fintype.sum_bijective (fun σ j => !σ j)
      (Function.Involutive.bijective fun σ => funext fun j => Bool.not_not _) _ _
      fun _ => rfl).symm
  have h2 : ∀ σ : Fin m → Bool, (if (fun j => !σ j) i then (1 : ℝ) else -1) =
      -(if σ i then (1 : ℝ) else -1) := by
    intro σ; cases hσ : σ i <;> simp [hσ]
  simp only [h2, Finset.sum_neg_distrib] at h
  linarith

/-- the empirical Rademacher average of a nonempty bounded family is nonnegative -/
lemma rad_avg_nonneg {P : Type*} {m : ℕ} (Θ : Set P) (hne : Θ.Nonempty) (a : P → Fin m → ℝ)
    (C : ℝ) (hC : ∀ p ∈ Θ, ∀ i, |a p i| ≤ C) :
    0 ≤ (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * a p i) '' Θ) := by
  obtain ⟨p0, hp0⟩ := hne
  apply mul_nonneg (by positivity)
  have hbdd : ∀ σ : Fin m → Bool, BddAbove ((fun p => (1 / (m : ℝ)) *
      ∑ i, (if σ i then (1 : ℝ) else -1) * a p i) '' Θ) := by
    intro σ
    refine ⟨(1 / (m : ℝ)) * ∑ _i : Fin m, C, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    have := hC p hp i
    split_ifs
    · linarith [le_abs_self (a p i)]
    · linarith [neg_abs_le (a p i)]
  calc (0 : ℝ) = ∑ σ : Fin m → Bool, (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * a p0 i := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [← Finset.sum_mul, sgn_sum_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    _ ≤ _ := Finset.sum_le_sum fun σ _ => le_csSup (hbdd σ) ⟨p0, hp0, rfl⟩

lemma avg_abs_le {m : ℕ} (hm : 0 < m) (c : Fin m → ℝ) (M : ℝ) (h : ∀ i, |c i| ≤ M) :
    |(1 / (m : ℝ)) * ∑ i, c i| ≤ M := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / m)]
  calc 1 / (m : ℝ) * |∑ i, c i| ≤ 1 / (m : ℝ) * ∑ _i : Fin m, M := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

lemma erc_abs_le {Z : Type*} {m : ℕ} (hm : 0 < m) (G : Set (Z → ℝ)) (hne : G.Nonempty)
    (S : Fin m → Z) (M : ℝ) (hM : ∀ g ∈ G, ∀ i, |g (S i)| ≤ M) :
    |EmpiricalRademacherComplexity G S| ≤ M := by
  obtain ⟨g0, hg0⟩ := hne
  have hF : ∀ σ : Fin m → Bool, ∀ g ∈ G,
      |(1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)| ≤ M := by
    intro σ g hg
    apply avg_abs_le hm
    intro i
    rw [abs_mul]
    have : |(if σ i then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    rw [this, one_mul]; exact hM g hg i
  have hsup : ∀ σ : Fin m → Bool, |sSup ((fun g : Z → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G)| ≤ M := by
    intro σ
    have hbdd : BddAbove ((fun g : Z → ℝ =>
        (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G) :=
      ⟨M, by rintro _ ⟨g, hg, rfl⟩; exact (le_abs_self _).trans (hF σ g hg)⟩
    rw [abs_le]; constructor
    · exact le_trans (by linarith [(abs_le.1 (hF σ g0 hg0)).1]) (le_csSup hbdd ⟨g0, hg0, rfl⟩)
    · exact csSup_le ⟨_, g0, hg0, rfl⟩ (by
        rintro _ ⟨g, hg, rfl⟩; exact (le_abs_self _).trans (hF σ g hg))
  unfold EmpiricalRademacherComplexity
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / 2 ^ m)]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hsup (fun _ => true))
  calc 1 / (2 : ℝ) ^ m * |∑ σ : Fin m → Bool, _| ≤ 1 / (2 : ℝ) ^ m * ∑ _σ : Fin m → Bool, M := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => hsup σ)
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp


lemma mlf_key (ρ : ℝ) (hρ : 0 < ρ) (x : ℝ) : MarginLossFunction ρ x = max 0 (min 1 (1 - x / ρ)) := by
  unfold MarginLossFunction
  split_ifs with h1 h2
  · have : x / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hρ.le
    rw [min_eq_left (by linarith)]
    simp
  · have h3 : x / ρ ≤ 1 := (div_le_one hρ).2 h2
    have h4 : 0 < x / ρ := div_pos (lt_of_not_ge h1) hρ
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · have h3 : 1 < x / ρ := (one_lt_div hρ).2 (lt_of_not_ge h2)
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma mlf_mono (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (u : ℝ) :
    MarginLossFunction a u ≤ MarginLossFunction b u := by
  rw [mlf_key a ha, mlf_key b (ha.trans_le hab)]
  rcases le_or_gt u 0 with hu | hu
  · have e1 : u / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu ha.le
    have e2 : u / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu (ha.le.trans hab)
    rw [min_eq_left (by linarith : (1:ℝ) ≤ 1 - u / a), min_eq_left (by linarith : (1:ℝ) ≤ 1 - u / b)]
  · apply max_le_max le_rfl
    apply min_le_min le_rfl
    have : u / b ≤ u / a := div_le_div_of_nonneg_left hu.le ha hab
    linarith

lemma sqrt_add_le' (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

lemma zeta_le : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) ∧
    ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  have h := hasSum_zeta_two
  have h1 : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).2 h
    simpa using this
  refine ⟨h1.summable, ?_⟩
  rw [h1.tsum_eq]
  have := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

lemma dyadic (r ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ r) : ∃ n : ℕ, r / 2 ^ (n + 1) < ρ ∧
    1 / (r / 2 ^ (n + 1)) ≤ 2 / ρ ∧ (n : ℝ) + 1 ≤ Real.logb 2 (2 * r / ρ) := by
  have hr : 0 < r := hρ.trans_le hρr
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (show (1:ℝ) ≤ r / ρ from (one_le_div hρ).2 hρr)
    (show (1:ℝ) < 2 by norm_num)
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hρ] at hn2
    linarith
  · rw [one_div_div, div_le_div_iff₀ hr hρ, pow_succ]
    rw [le_div_iff₀ hρ] at hn1
    nlinarith
  · rw [show 2 * r / ρ = 2 * (r / ρ) by ring, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num)]
    have : (n : ℝ) ≤ Real.logb 2 (r / ρ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      rw [Real.rpow_natCast]; exact hn1
    linarith

lemma log_dk2 (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    Real.log (2 / ((δ / 2) * (1 / ((n : ℝ) + 1) ^ 2))) =
      Real.log (4 / δ) + 2 * Real.log ((n : ℝ) + 1) := by
  rw [show 2 / ((δ / 2) * (1 / ((n : ℝ) + 1) ^ 2)) = (4 / δ) * ((n : ℝ) + 1) ^ 2 by field_simp; ring]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast; ring

lemma log_dk (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    Real.log (1 / ((δ / 2) * (1 / ((n : ℝ) + 1) ^ 2))) =
      Real.log (2 / δ) + 2 * Real.log ((n : ℝ) + 1) := by
  rw [show 1 / ((δ / 2) * (1 / ((n : ℝ) + 1) ^ 2)) = (2 / δ) * ((n : ℝ) + 1) ^ 2 by field_simp]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast; ring

end UniRho

open UniRho in
theorem solution
    {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (k : ℕ) (hk : 2 ≤ k) (f : X → Fin k) (hf : Measurable f) (H : Set (X × Fin k → ℝ))
    (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z : X × Fin k, |h z| ≤ M)
    (hHmeas : ∀ h ∈ H, ∀ y : Fin k, Measurable (fun x => h (x, y)))
    (m : ℕ) (hm : 0 < m)
    (r : ℝ) (hr : 0 < r)
    (hΦ : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → Measurable (fun S : Fin m → X => sSup ((fun h : X × Fin k → ℝ =>
      (∫ x, MarginLossFunction ρ (MarginFunction h x (f x)) ∂D) - EmpiricalMarginLoss ρ S f h) '' H)))
    (hghost : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → Measurable (fun Z : (Fin m → X) × (Fin m → X) =>
      sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (MarginLossFunction ρ (MarginFunction h (Z.2 i) (f (Z.2 i))) -
        MarginLossFunction ρ (MarginFunction h (Z.1 i) (f (Z.1 i))))) '' H)))
    (hrad : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → ∀ σ : Fin m → Bool, Measurable (fun S : Fin m → X =>
      sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
        MarginLossFunction ρ (MarginFunction h (S i) (f (S i)))) '' H)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ H, ∀ ρ ∈ Set.Ioc (0 : ℝ) r, GeneralizationError D f h ≤
        EmpiricalMarginLoss ρ S f h + (8 * (k : ℝ) / ρ) * EmpiricalRademacherComplexity (Proj1 H) S +
          3 * Real.sqrt (Real.log (Real.logb 2 (2 * r / ρ)) / m) +
          3 * Real.sqrt (Real.log (4 / δ) / (2 * m))}).toReal := by
  classical
  rcases H.eq_empty_or_nonempty with hHe | ⟨h0, hh0⟩
  · have : {S : Fin m → X | ∀ h ∈ H, ∀ ρ ∈ Set.Ioc (0 : ℝ) r, GeneralizationError D f h ≤
        EmpiricalMarginLoss ρ S f h + (8 * (k : ℝ) / ρ) * EmpiricalRademacherComplexity (Proj1 H) S +
          3 * Real.sqrt (Real.log (Real.logb 2 (2 * r / ρ)) / m) +
          3 * Real.sqrt (Real.log (4 / δ) / (2 * m))} = Set.univ := by
      ext S; simp [hHe]
    rw [this, measure_univ]; simp; linarith
  obtain ⟨M, hM⟩ := hHb
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  have hP1ne : (Proj1 H).Nonempty := ⟨_, h0, hh0, ⟨0, by omega⟩, rfl⟩
  have hR0 : ∀ S : Fin m → X, 0 ≤ EmpiricalRademacherComplexity (Proj1 H) S := by
    intro S
    unfold EmpiricalRademacherComplexity
    exact rad_avg_nonneg (Proj1 H) hP1ne (fun g i => g (S i)) M
      (by rintro _ ⟨h, hh, y, rfl⟩ i; exact hM h hh _)
  have hmarg : ∀ h ∈ H, Measurable fun x => MarginFunction h x (f x) := fun h hh =>
    margin_measurable (fun x y => h (x, y)) (hHmeas h hh) f hf
  set ρs : ℕ → ℝ := fun n => r / 2 ^ (n + 1) with hρsdef
  have hρs : ∀ n, 0 < ρs n := fun n => by positivity
  have hρsr : ∀ n, ρs n ≤ r := fun n => div_le_self hr.le (one_le_pow₀ (by norm_num))
  set δs : ℕ → ℝ := fun n => (δ / 2) * (1 / ((n : ℝ) + 1) ^ 2) with hδsdef
  have hδs : ∀ n, 0 < δs n := fun n => by positivity
  have hδs1 : ∀ n, δs n < 1 := by
    intro n
    have h1 : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    show (δ / 2) * (1 / ((n : ℝ) + 1) ^ 2) < 1
    nlinarith [show (0:ℝ) ≤ 1 / ((n : ℝ) + 1) ^ 2 by positivity]
  set G : ℕ → Set (X → ℝ) := fun n =>
    {g | ∃ h ∈ H, g = fun x => MarginLossFunction (ρs n) (MarginFunction h x (f x))} with hGdef
  set t : ℕ → ℝ := fun n => 3 * Real.sqrt (Real.log (2 / δs n) / (2 * m)) with htdef
  set A : ℕ → Set (Fin m → X) := fun n => {S | sSup ((fun g : X → ℝ =>
      (∫ z, g z ∂D) - (1 / (m : ℝ)) * ∑ i, g (S i)) '' G n) ≤
      2 * EmpiricalRademacherComplexity (G n) S + t n} with hAdef
  have hGimg : ∀ n, G n = (fun h : X × Fin k → ℝ =>
      fun x => MarginLossFunction (ρs n) (MarginFunction h x (f x))) '' H := by
    intro n
    ext g; simp only [hGdef, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
    · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
  have hΦ' : ∀ n, Measurable (fun S : Fin m → X =>
      sSup ((fun g : X → ℝ => (∫ z, g z ∂D) - (1 / (m : ℝ)) * ∑ i, g (S i)) '' G n)) := by
    intro n
    convert hΦ (ρs n) (hρs n) (hρsr n) using 3 with S
    rw [hGimg, Set.image_image]
    rfl
  have hrad' : ∀ n, ∀ σ : Fin m → Bool, Measurable (fun S : Fin m → X =>
      sSup ((fun g : X → ℝ => (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i)) ''
        G n)) := by
    intro n σ
    convert hrad (ρs n) (hρs n) (hρsr n) σ using 3 with S
    rw [hGimg, Set.image_image]
  have hERm : ∀ n, Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (G n) S) := by
    intro n
    unfold EmpiricalRademacherComplexity
    exact (Finset.measurable_sum _ fun σ _ => hrad' n σ).const_mul _
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_le (hΦ' n) (((hERm n).const_mul 2).add measurable_const)
  have hAμ : ∀ n, 1 - δs n ≤ (μ (A n)).toReal := by
    intro n
    have hGb : ∀ g ∈ G n, ∀ z, g z ∈ Set.Icc (0 : ℝ) 1 := by
      rintro _ ⟨h, hh, rfl⟩ z; exact mlf_mem (ρs n) (hρs n) _
    have hGm : ∀ g ∈ G n, Measurable g := by
      rintro _ ⟨h, hh, rfl⟩; exact (mlf_measurable (ρs n) (hρs n)).comp (hmarg h hh)
    have hghost' : Measurable (fun W : (Fin m → X) × (Fin m → X) =>
        sSup ((fun g : X → ℝ => (1 / (m : ℝ)) * ∑ i, (g (W.2 i) - g (W.1 i))) '' G n)) := by
      convert hghost (ρs n) (hρs n) (hρsr n) using 3 with W
      rw [hGimg, Set.image_image]
    have := rademacher_bound_empirical_measurable_suprema D (G n) hGb hGm m hm (hΦ' n) hghost'
      (hrad' n) (δs n) (hδs n) (hδs1 n)
    refine this.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    intro S hS
    simp only [Set.mem_setOf_eq] at hS
    change sSup ((fun g : X → ℝ => (∫ z, g z ∂D) - (1 / (m : ℝ)) * ∑ i, g (S i)) '' G n) ≤
      2 * EmpiricalRademacherComplexity (G n) S + t n
    refine csSup_le ⟨_, _, ⟨h0, hh0, rfl⟩, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    have := hS g hg
    simp only [htdef]
    linarith
  have hAc : ∀ n, μ (A n)ᶜ ≤ ENNReal.ofReal (δs n) := by
    intro n
    have h1 : μ (A n) + μ (A n)ᶜ = 1 := by rw [measure_add_measure_compl (hAm n), measure_univ]
    have h2 : (μ (A n)).toReal + (μ (A n)ᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h1]; simp
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A n)ᶜ)]
    exact ENNReal.ofReal_le_ofReal (by linarith [hAμ n])
  have hsum : ∑' n, ENNReal.ofReal (δs n) ≤ ENNReal.ofReal δ := by
    obtain ⟨hs, hle⟩ := zeta_le
    have hs' : Summable δs := hs.mul_left (δ / 2)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hδs n).le) hs']
    apply ENNReal.ofReal_le_ofReal
    have : ∑' n, δs n = (δ / 2) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := tsum_mul_left
    rw [this]; nlinarith
  set A' := ⋂ n, A n with hA'def
  have hA'm : MeasurableSet A' := MeasurableSet.iInter hAm
  have hA'c : μ A'ᶜ ≤ ENNReal.ofReal δ := by
    rw [hA'def, Set.compl_iInter]
    exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hAc).trans hsum)
  have hA'μ : 1 - δ ≤ (μ A').toReal := by
    have h1 : μ A' + μ A'ᶜ = 1 := by rw [measure_add_measure_compl hA'm, measure_univ]
    have h2 : (μ A').toReal + (μ A'ᶜ).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h1]; simp
    have h3 : (μ A'ᶜ).toReal ≤ δ := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA'c
      rwa [ENNReal.toReal_ofReal hδ.le] at this
    linarith
  refine hA'μ.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS h hh ρ ⟨hρ0, hρr⟩
  obtain ⟨n, hn1, hn2, hn3⟩ := dyadic r ρ hρ0 hρr
  have hSn : S ∈ A n := Set.mem_iInter.1 hS n
  simp only [hAdef, Set.mem_setOf_eq] at hSn
  have hbdd : BddAbove ((fun g : X → ℝ => (∫ z, g z ∂D) - (1 / (m : ℝ)) * ∑ i, g (S i)) '' G n) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨g, ⟨p, hp, rfl⟩, rfl⟩
    have hint : (∫ z, MarginLossFunction (ρs n) (MarginFunction p z (f z)) ∂D) ≤ 1 := by
      calc (∫ z, MarginLossFunction (ρs n) (MarginFunction p z (f z)) ∂D) ≤ ∫ _z, (1 : ℝ) ∂D :=
            integral_mono (Integrable.of_mem_Icc 0 1
              ((mlf_measurable (ρs n) (hρs n)).comp (hmarg p hp)).aemeasurable
              (ae_of_all _ fun z => mlf_mem (ρs n) (hρs n) _)) (integrable_const _)
              fun z => (mlf_mem (ρs n) (hρs n) _).2
        _ = 1 := by simp
    have : 0 ≤ (1 / (m : ℝ)) * ∑ i, MarginLossFunction (ρs n) (MarginFunction p (S i) (f (S i))) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (mlf_mem (ρs n) (hρs n) _).1)
    simp only
    linarith
  have hle := le_csSup hbdd ⟨_, ⟨h, hh, rfl⟩, rfl⟩
  simp only at hle
  have hrisk := risk_le_integral D (ρs n) (hρs n) f h (hmarg h hh)
  have hRG := margin_loss_rademacher_le_proj1 k hk H ⟨M, hM⟩ f (ρs n) (hρs n) m S
  have havg : (1 / (m : ℝ)) * ∑ i, MarginLossFunction (ρs n) (MarginFunction h (S i) (f (S i))) ≤
      EmpiricalMarginLoss ρ S f h := by
    unfold EmpiricalMarginLoss
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum fun i _ => mlf_mono _ _ (hρs n) hn1.le _
  set R := EmpiricalRademacherComplexity (Proj1 H) S with hRdef
  have hcoef : 2 * ((2 * (k : ℝ) / ρs n) * R) ≤ (8 * (k : ℝ) / ρ) * R := by
    have e1 : 2 * ((2 * (k : ℝ) / ρs n) * R) = (4 * (k : ℝ)) * ((1 / ρs n) * R) := by ring
    have e2 : (8 * (k : ℝ) / ρ) * R = (4 * (k : ℝ)) * ((2 / ρ) * R) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn2 (hR0 S)) (by positivity)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : t n ≤ 3 * Real.sqrt (Real.log (Real.logb 2 (2 * r / ρ)) / m) +
      3 * Real.sqrt (Real.log (4 / δ) / (2 * m)) := by
    simp only [htdef, hδsdef]
    rw [log_dk2 δ hδ n]
    have hlog0 : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
    have hl2 : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    have key : Real.sqrt ((Real.log (4 / δ) + 2 * Real.log ((n : ℝ) + 1)) / (2 * m)) ≤
        Real.sqrt (Real.log (Real.logb 2 (2 * r / ρ)) / m) + Real.sqrt (Real.log (4 / δ) / (2 * m)) := by
      calc Real.sqrt ((Real.log (4 / δ) + 2 * Real.log ((n : ℝ) + 1)) / (2 * m))
          = Real.sqrt (Real.log (4 / δ) / (2 * m) + Real.log ((n : ℝ) + 1) / m) := by
            congr 1; field_simp
        _ ≤ Real.sqrt (Real.log (4 / δ) / (2 * m)) + Real.sqrt (Real.log ((n : ℝ) + 1) / m) :=
            sqrt_add_le' _ _ (by positivity) (by positivity)
        _ ≤ Real.sqrt (Real.log (4 / δ) / (2 * m)) +
            Real.sqrt (Real.log (Real.logb 2 (2 * r / ρ)) / m) := by
            gcongr
        _ = _ := add_comm _ _
    linarith
  have hfin : 2 * EmpiricalRademacherComplexity (G n) S ≤ 2 * ((2 * (k : ℝ) / ρs n) * R) := by
    have := hRG; linarith
  linarith
