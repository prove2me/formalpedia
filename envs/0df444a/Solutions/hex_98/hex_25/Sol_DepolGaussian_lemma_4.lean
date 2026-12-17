-- Prove2me | solution 1 for DepolGaussian.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:27:22.145232+00:00
-- url     : https://prove2.me/submissions/bdb1bc04-eec2-4fc0-bd7b-c935da6be747

import Mathlib
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

/-- Hoeffding's lemma for a Bernoulli variable: `(1-p) + p e^t ≤ exp(tp + t²/8)`. -/
private lemma hoeffding_bernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    (1 - p) + p * Real.exp t ≤ Real.exp (t * p + t ^ 2 / 8) := by
  set μ : Measure Bool := ENNReal.ofReal (1 - p) • Measure.dirac false +
    ENNReal.ofReal p • Measure.dirac true with hμ
  have hμf : μ {false} = ENNReal.ofReal (1 - p) := by simp [hμ]
  have hμt : μ {true} = ENNReal.ofReal p := by simp [hμ]
  have hμuniv : μ Set.univ = 1 := by
    simp only [hμ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp0]
    simp
  haveI : IsProbabilityMeasure μ := ⟨hμuniv⟩
  have hrf : μ.real {false} = 1 - p := by
    rw [Measure.real, hμf, ENNReal.toReal_ofReal (by linarith)]
  have hrt : μ.real {true} = p := by
    rw [Measure.real, hμt, ENNReal.toReal_ofReal hp0]
  set X : Bool → ℝ := fun b => (if b then 1 else 0) - p with hX
  have hm : AEMeasurable X μ := (measurable_of_finite X).aemeasurable
  have hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-p) (1 - p) :=
    Filter.Eventually.of_forall (fun b => by
      cases b <;> simp [hX] <;> linarith)
  have hc : μ[X] = 0 := by
    rw [integral_fintype (Integrable.of_finite)]
    simp [hX, hrf, hrt]
    ring
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hb hc
  have hmgf := hsub.mgf_le t
  have hval : mgf X μ t = (1 - p) * Real.exp (-(t * p)) + p * Real.exp (t * (1 - p)) := by
    rw [mgf, integral_fintype (Integrable.of_finite)]
    simp [hX, hrf, hrt]
    ring_nf
  have hc' : (((‖(1 - p) - -p‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by
    have : (1 - p) - -p = (1 : ℝ) := by ring
    rw [this]
    simp
    norm_num
  rw [hval, hc'] at hmgf
  have key : (1 - p) + p * Real.exp t =
      Real.exp (t * p) * ((1 - p) * Real.exp (-(t * p)) + p * Real.exp (t * (1 - p))) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (Real.exp (t * p)) (1 - p), mul_assoc,
      ← Real.exp_add, mul_comm (Real.exp (t * p)) p, mul_assoc, ← Real.exp_add]
    simp only [add_neg_cancel, Real.exp_zero, mul_one]
    ring_nf
  rw [key, show t * p + t ^ 2 / 8 = t * p + 1 / 4 * t ^ 2 / 2 by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le

private lemma binom_mgf (p t : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * Real.exp (t * j) =
      ((1 - p) + p * Real.exp t) ^ n := by
  rw [add_comm (1 - p), add_pow]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_pow, mul_comm t, Real.exp_nat_mul]
  ring

/-- Chernoff bound with an arbitrary exponent `λ` for the binomial distribution. -/
private lemma binom_chernoff (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (lam c : ℝ)
    (F : Finset ℕ) (hF : F ⊆ Finset.range (n + 1)) (hFc : ∀ j ∈ F, 0 ≤ lam * ((j : ℝ) - c)) :
    ∑ j ∈ F, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) ≤
      Real.exp (-(lam * c) + n * (lam * p + lam ^ 2 / 8)) := by
  have hterm : ∀ j, 0 ≤ (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := fun j => by
    have : 0 ≤ 1 - p := by linarith
    positivity
  calc ∑ j ∈ F, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
      ≤ ∑ j ∈ F, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * Real.exp (lam * ((j : ℝ) - c)) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have : 1 ≤ Real.exp (lam * ((j : ℝ) - c)) := Real.one_le_exp (hFc j hj)
        nlinarith [hterm j]
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * Real.exp (lam * ((j : ℝ) - c)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hF (fun j _ _ => mul_nonneg (hterm j) (Real.exp_pos _).le)
    _ = Real.exp (-(lam * c)) * ((1 - p) + p * Real.exp lam) ^ n := by
        rw [← binom_mgf, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [show lam * ((j : ℝ) - c) = lam * j + -(lam * c) by ring, Real.exp_add]
        ring
    _ ≤ Real.exp (-(lam * c)) * Real.exp (lam * p + lam ^ 2 / 8) ^ n := by
        have h0 : 0 ≤ (1 - p) + p * Real.exp lam := by
          have : 0 ≤ 1 - p := by linarith
          have : 0 ≤ p * Real.exp lam := mul_nonneg hp0 (Real.exp_pos _).le
          linarith
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ h0 (hoeffding_bernoulli p hp0 hp1 lam) n) (Real.exp_pos _).le
    _ = Real.exp (-(lam * c) + n * (lam * p + lam ^ 2 / 8)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]

/-- Two-sided Hoeffding bound for the binomial distribution. -/
private lemma binom_two_sided (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (hn : 1 ≤ n) (s : ℝ)
    (hs : 0 < s) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => s < |(j : ℝ) / n - p|),
        (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) ≤ 2 * Real.exp (-(2 * n * s ^ 2)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set F := (Finset.range (n + 1)).filter (fun j : ℕ => s < |(j : ℝ) / n - p|)
  set F1 := (Finset.range (n + 1)).filter (fun j : ℕ => (n : ℝ) * (p + s) < j)
  set F2 := (Finset.range (n + 1)).filter (fun j : ℕ => (j : ℝ) < n * (p - s))
  have hsub : F ⊆ F1 ∪ F2 := by
    intro j hj
    simp only [F, Finset.mem_filter] at hj
    obtain ⟨hjr, hjs⟩ := hj
    rw [Finset.mem_union]
    rcases lt_abs.mp hjs with h | h
    · left
      simp only [F1, Finset.mem_filter]
      refine ⟨hjr, ?_⟩
      rw [lt_sub_iff_add_lt, lt_div_iff₀ hnpos] at h
      linarith
    · right
      simp only [F2, Finset.mem_filter]
      refine ⟨hjr, ?_⟩
      have h' : (j : ℝ) / n < p - s := by linarith
      rw [div_lt_iff₀ hnpos] at h'
      linarith
  have hterm : ∀ j, 0 ≤ (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := fun j => by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have h1 := binom_chernoff p hp0 hp1 n (4 * s) (n * (p + s)) F1 (Finset.filter_subset _ _)
    (fun j hj => by
      simp only [F1, Finset.mem_filter] at hj
      have := hj.2
      nlinarith)
  have h2 := binom_chernoff p hp0 hp1 n (-(4 * s)) (n * (p - s)) F2 (Finset.filter_subset _ _)
    (fun j hj => by
      simp only [F2, Finset.mem_filter] at hj
      have := hj.2
      nlinarith)
  have e1 : -(4 * s * (n * (p + s))) + n * (4 * s * p + (4 * s) ^ 2 / 8) = -(2 * n * s ^ 2) := by ring
  have e2 : -(-(4 * s) * (n * (p - s))) + n * (-(4 * s) * p + (-(4 * s)) ^ 2 / 8) =
      -(2 * n * s ^ 2) := by ring
  rw [e1] at h1
  rw [e2] at h2
  calc ∑ j ∈ F, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
      ≤ ∑ j ∈ F1 ∪ F2, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hterm j)
    _ ≤ ∑ j ∈ F1, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) +
        ∑ j ∈ F2, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) :=
        by
          have := Finset.sum_union_inter (s₁ := F1) (s₂ := F2)
            (f := fun j => (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j))
          have hnn : 0 ≤ ∑ j ∈ F1 ∩ F2, (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) :=
            Finset.sum_nonneg (fun j _ => hterm j)
          linarith
    _ ≤ 2 * Real.exp (-(2 * n * s ^ 2)) := by linarith


open DepolGaussian in
theorem solution (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (δ₂ : ℝ) (hδ0 : 0 < δ₂) (hδ1 : δ₂ ≤ 1)
    (N : ℕ) (hN : 1 / δ₂ * ((1 - η) / (1 + η)) < (N : ℝ)) :
    ∑ s ∈ (Finset.range (N + 1)).filter
        (fun s : ℕ => δ₂ < |(s : ℝ) / N - 2 * η / (1 + η)|), piS η N s ≤
      (1 + η) / η * Real.exp (4 * (1 - η) / (1 + η)) *
        Real.exp (-(2 * (N : ℝ) ^ 2 * δ₂ ^ 2) / ((N : ℝ) + 1)) := by
  set P := 2 * η / (1 + η) with hP
  set Q := (1 - η) / (1 + η) with hQ
  have h1η : 0 < 1 + η := by linarith
  have hPQ : 1 - P = Q := by rw [hP, hQ]; field_simp; ring
  have hP0 : 0 ≤ P := by positivity
  have hP1 : P ≤ 1 := by linarith [show 0 ≤ Q from div_nonneg (by linarith) h1η.le]
  have hQ0 : 0 ≤ Q := div_nonneg (by linarith) h1η.le
  have hNQ : Q < N * δ₂ := by
    have := hN
    rw [one_div, ← div_eq_inv_mul, div_lt_iff₀ hδ0] at this
    linarith
  have hNpos : (0 : ℝ) < N := by
    have : 0 < (N : ℝ) * δ₂ := lt_of_le_of_lt hQ0 hNQ
    exact pos_of_mul_pos_left this hδ0.le
  have hN1 : 1 ≤ N := by exact_mod_cast hNpos
  set t := ((N : ℝ) * δ₂ - Q) / ((N : ℝ) + 1) with ht
  have htpos : 0 < t := div_pos (by linarith) (by linarith)
  set S := (Finset.range (N + 1)).filter
    (fun s : ℕ => δ₂ < |(s : ℝ) / N - 2 * η / (1 + η)|) with hS
  set g : ℕ → ℝ := fun j => ((N + 1).choose j : ℝ) * P ^ j * (1 - P) ^ (N + 1 - j) with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => by
    simp only [hg]
    have : 0 ≤ 1 - P := by linarith
    positivity
  -- pointwise bound on π_s
  have hpt : ∀ s ∈ S, piS η N s ≤ (1 + η) / (2 * η) * g (s + 1) := by
    intro s hs
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨k, rfl⟩ : ∃ k, N = s + k := ⟨N - s, by omega⟩
    have hden : (1 + η) ^ (s + k) * (2 * η) ≤ (1 + η) ^ (s + k + 1) - (1 - η) ^ (s + k + 1) := by
      have h1 : (1 - η) ^ (s + k) ≤ (1 + η) ^ (s + k) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have h2 : 0 ≤ 1 - η := by linarith
      rw [pow_succ, pow_succ]
      nlinarith
    have hden0 : 0 < (1 + η) ^ (s + k) * (2 * η) := by positivity
    unfold piS
    have hnum0 : 0 ≤ ((s + k + 1).choose (s + 1) : ℝ) * (2 * η) ^ (s + 1) * (1 - η) ^ (s + k - s) := by
      have : 0 ≤ 1 - η := by linarith
      positivity
    calc ((s + k + 1).choose (s + 1) : ℝ) * (2 * η) ^ (s + 1) * (1 - η) ^ (s + k - s) /
          ((1 + η) ^ (s + k + 1) - (1 - η) ^ (s + k + 1))
        ≤ ((s + k + 1).choose (s + 1) : ℝ) * (2 * η) ^ (s + 1) * (1 - η) ^ (s + k - s) /
          ((1 + η) ^ (s + k) * (2 * η)) := div_le_div_of_nonneg_left hnum0 hden0 hden
      _ = (1 + η) / (2 * η) * g (s + 1) := by
          simp only [hg]
          rw [show s + k - s = k by omega, show s + k + 1 - (s + 1) = k by omega, hPQ, hP, hQ,
            div_pow, div_pow, pow_succ (2 * η) s, pow_succ (1 + η) s, pow_add (1 + η) s k]
          field_simp
  -- the shifted index lands in the binomial tail
  set T := (Finset.range (N + 1 + 1)).filter
    (fun j : ℕ => t < |(j : ℝ) / ((N + 1 : ℕ) : ℝ) - P|) with hT
  have hinj : Set.InjOn (fun s : ℕ => s + 1) S := by
    intro a _ b _ hab
    simpa using hab
  have himg : S.image (fun s : ℕ => s + 1) ⊆ T := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨s, hs, rfl⟩ := hj
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨hsN, hsδ⟩ := hs
    simp only [hT, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hN1' : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hid : ((s + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) - P =
        (N : ℝ) / ((N : ℝ) + 1) * ((s : ℝ) / N - P) + Q / ((N : ℝ) + 1) := by
      rw [← hPQ]
      push_cast
      field_simp
      ring
    rw [hid]
    rw [← hP] at hsδ
    rcases lt_abs.mp hsδ with h | h
    · -- upper deviation
      have h' : (N : ℝ) * δ₂ < (N : ℝ) * ((s : ℝ) / N - P) := mul_lt_mul_of_pos_left h hNpos
      have : t < (N : ℝ) / ((N : ℝ) + 1) * ((s : ℝ) / N - P) + Q / ((N : ℝ) + 1) := by
        rw [ht, div_mul_eq_mul_div, ← add_div, div_lt_div_iff_of_pos_right hN1']
        linarith
      exact lt_of_lt_of_le this (le_abs_self _)
    · have h' : (N : ℝ) * δ₂ < (N : ℝ) * (-((s : ℝ) / N - P)) := mul_lt_mul_of_pos_left h hNpos
      have : (N : ℝ) / ((N : ℝ) + 1) * ((s : ℝ) / N - P) + Q / ((N : ℝ) + 1) < -t := by
        rw [ht, div_mul_eq_mul_div, ← add_div, ← neg_div, div_lt_div_iff_of_pos_right hN1']
        linarith
      exact lt_of_lt_of_le (lt_neg.mp this) (neg_le_abs _)
  -- the exponent
  have hexp : -(2 * ((N + 1 : ℕ) : ℝ) * t ^ 2) ≤
      4 * (1 - η) / (1 + η) + -(2 * (N : ℝ) ^ 2 * δ₂ ^ 2) / ((N : ℝ) + 1) := by
    have hN1' : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have e : 2 * ((N + 1 : ℕ) : ℝ) * t ^ 2 = 2 * ((N : ℝ) * δ₂ - Q) ^ 2 / ((N : ℝ) + 1) := by
      rw [ht]; push_cast; field_simp
    rw [e, show 4 * (1 - η) / (1 + η) = 4 * Q by rw [hQ]; ring]
    rw [neg_div, ← sub_eq_add_neg, neg_le, neg_sub, le_div_iff₀ hN1']
    have hNδ : (N : ℝ) * δ₂ ≤ (N : ℝ) + 1 := by nlinarith
    rw [sub_mul, div_mul_cancel₀ _ hN1'.ne']
    nlinarith [sq_nonneg Q]
  calc ∑ s ∈ S, piS η N s ≤ ∑ s ∈ S, (1 + η) / (2 * η) * g (s + 1) := Finset.sum_le_sum hpt
    _ = (1 + η) / (2 * η) * ∑ j ∈ S.image (fun s : ℕ => s + 1), g j := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ (1 + η) / (2 * η) * ∑ j ∈ T, g j := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun j _ _ => hg0 j)
    _ ≤ (1 + η) / (2 * η) * (2 * Real.exp (-(2 * ((N + 1 : ℕ) : ℝ) * t ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact binom_two_sided P hP0 hP1 (N + 1) (by omega) t htpos
    _ ≤ (1 + η) / (2 * η) * (2 * Real.exp (4 * (1 - η) / (1 + η) +
          -(2 * (N : ℝ) ^ 2 * δ₂ ^ 2) / ((N : ℝ) + 1))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
    _ = (1 + η) / η * Real.exp (4 * (1 - η) / (1 + η)) *
          Real.exp (-(2 * (N : ℝ) ^ 2 * δ₂ ^ 2) / ((N : ℝ) + 1)) := by
        rw [Real.exp_add]
        field_simp
