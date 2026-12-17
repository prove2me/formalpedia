-- Prove2me | solution 1 for DepolGaussian.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:24:34.795849+00:00
-- url     : https://prove2.me/submissions/9d7cbb8e-53d2-4962-896e-c0b40b163fb9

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
private lemma qN_mul (η : ℝ) (N : ℕ) :
    qN η N * (aη η - bη η) = aη η ^ (N + 1) - bη η ^ (N + 1) := by
  have h := geom_sum₂_mul (bη η) (aη η) (N + 1)
  have hq : qN η N = ∑ i ∈ Finset.range (N + 1), bη η ^ i * aη η ^ (N + 1 - 1 - i) := by
    unfold qN
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show N + 1 - 1 - k = N - k by omega]
    ring
  rw [hq]
  linarith [h]

open DepolGaussian in
theorem solution (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (δ₁ : ℝ) (hδ : 0 < δ₁) (M : ℕ)
    (hM : 1 ≤ M) :
    ∑ N ∈ (Finset.range (M + 1)).filter
        (fun N : ℕ => N % 2 = M % 2 ∧ δ₁ < |(N : ℝ) / M - η|), pN η M N ≤
      (1 + η) / η * Real.exp (-(M * δ₁ ^ 2) / 2) := by
  set a := aη η with ha
  set b := bη η with hb
  have hab1 : a + b = 1 := by rw [ha, hb, aη, bη]; ring
  have habη : a - b = η := by rw [ha, hb, aη, bη]; ring
  have hb0 : 0 ≤ b := by rw [hb, bη]; linarith
  have ha0 : 0 < a := by rw [ha, aη]; linarith
  have hb1 : b ≤ 1 := by linarith
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set S := (Finset.range (M + 1)).filter
    (fun N : ℕ => N % 2 = M % 2 ∧ δ₁ < |(N : ℝ) / M - η|) with hS
  set g : ℕ → ℝ := fun j => (M.choose j : ℝ) * b ^ j * (1 - b) ^ (M - j) with hg
  set f : ℕ → ℕ := fun N => (M - N) / 2 with hf
  have hg0 : ∀ j, 0 ≤ g j := fun j => by
    simp only [hg]
    have : 0 ≤ 1 - b := by linarith
    positivity
  -- pointwise bound
  have hpt : ∀ N ∈ S, pN η M N ≤ a / η * g (f N) := by
    intro N hN
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hN
    obtain ⟨hNM, hpar, -⟩ := hN
    set j := (M - N) / 2 with hj
    have hNj : N + 2 * j = M := by omega
    have hmult : (multN M N : ℝ) ≤ (M.choose j : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    have hq : qN η N ≤ a ^ (N + 1) / η := by
      have hqm := qN_mul η N
      rw [← ha, ← hb, habη] at hqm
      rw [le_div_iff₀ hη0, hqm]
      have : 0 ≤ b ^ (N + 1) := pow_nonneg hb0 _
      linarith
    have hq0 : 0 ≤ qN η N := by
      unfold qN
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (pow_nonneg ha0.le _) (pow_nonneg hb0 _))
    unfold pN
    rw [← ha, ← hb, ← hj]
    have hab0 : 0 ≤ (a * b) ^ j := pow_nonneg (mul_nonneg ha0.le hb0) _
    calc (multN M N : ℝ) * (a * b) ^ j * qN η N
        ≤ (M.choose j : ℝ) * (a * b) ^ j * (a ^ (N + 1) / η) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hmult hab0) hq hq0
          positivity
      _ = a / η * g (f N) := by
          simp only [hg, hf]
          rw [← hj, show 1 - b = a by linarith, show M - j = N + j by omega]
          field_simp
          ring
  -- the image lands in the binomial tail
  have hinj : Set.InjOn f S := by
    intro N hN N' hN' hfeq
    simp only [hS, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hN hN'
    simp only [hf] at hfeq
    omega
  set T := (Finset.range (M + 1)).filter (fun j : ℕ => δ₁ / 2 < |(j : ℝ) / M - b|) with hT
  have himg : S.image f ⊆ T := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨N, hN, rfl⟩ := hj
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hN
    obtain ⟨hNM, hpar, hδN⟩ := hN
    simp only [hT, Finset.mem_filter, Finset.mem_range, hf]
    refine ⟨by omega, ?_⟩
    have hNj : (N : ℝ) + 2 * (((M - N) / 2 : ℕ) : ℝ) = M := by
      have : N + 2 * ((M - N) / 2) = M := by omega
      exact_mod_cast this
    have hkey : (N : ℝ) / M - η = -2 * ((((M - N) / 2 : ℕ) : ℝ) / M - b) := by
      have hη' : η = 1 - 2 * b := by linarith
      have hN' : (N : ℝ) = M - 2 * (((M - N) / 2 : ℕ) : ℝ) := by linarith
      rw [hη', hN']
      field_simp
      ring
    rw [hkey, abs_mul, abs_neg, abs_two] at hδN
    linarith
  calc ∑ N ∈ S, pN η M N ≤ ∑ N ∈ S, a / η * g (f N) := Finset.sum_le_sum hpt
    _ = a / η * ∑ j ∈ S.image f, g j := by rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ a / η * ∑ j ∈ T, g j := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun j _ _ => hg0 j)
    _ ≤ a / η * (2 * Real.exp (-(2 * M * (δ₁ / 2) ^ 2))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact binom_two_sided b hb0 hb1 M hM (δ₁ / 2) (by linarith)
    _ = (1 + η) / η * Real.exp (-(M * δ₁ ^ 2) / 2) := by
        rw [ha, aη]
        rw [show -(2 * (M : ℝ) * (δ₁ / 2) ^ 2) = -(M * δ₁ ^ 2) / 2 by ring]
        field_simp
