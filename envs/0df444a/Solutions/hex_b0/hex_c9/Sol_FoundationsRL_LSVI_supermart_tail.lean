-- Prove2me | solution 1 for FoundationsRL.LSVI.supermart_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:14.08946+00:00
-- url     : https://prove2.me/submissions/8e1efe22-b406-4203-8ab2-23132b165d63

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux

open MeasureTheory ProbabilityTheory

open FoundationsRL.LSVI

lemma ST_hoeff (m s : ℝ) (h0 : m ≤ 0) (h2 : 0 ≤ m + 2) :
    ((m + 2) * Real.exp (s * m) - m * Real.exp (s * (m + 2))) / 2 ≤ Real.exp (s ^ 2 / 2) := by
  set p : ℝ := -m / 2 with hp
  have hp0 : 0 ≤ p := by rw [hp]; linarith
  have hp1 : 0 ≤ 1 - p := by rw [hp]; linarith
  set ν : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac m +
    ENNReal.ofReal p • Measure.dirac (m + 2) with hν
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂ν = (1 - p) * f m + p * f (m + 2) := by
    intro f
    rw [hν, integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac]
    · simp [ENNReal.toReal_ofReal hp1, ENNReal.toReal_ofReal hp0, smul_eq_mul]
    · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  haveI : IsProbabilityMeasure ν := by
    constructor
    rw [hν]
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp1 hp0]; simp
  have hb : ∀ᵐ x ∂ν, (id x : ℝ) ∈ Set.Icc m (m + 2) := by
    rw [ae_iff]
    rw [hν]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have e1 : Measure.dirac m {a : ℝ | ¬ id a ∈ Set.Icc m (m + 2)} = 0 := by
      rw [Measure.dirac_apply' _ (by measurability)]
      simp [Set.indicator, show m ≤ m + 2 by linarith]
    have e2 : Measure.dirac (m + 2) {a : ℝ | ¬ id a ∈ Set.Icc m (m + 2)} = 0 := by
      rw [Measure.dirac_apply' _ (by measurability)]
      simp [Set.indicator, show m ≤ m + 2 by linarith]
    rw [e1, e2]; simp
  have hc : ν[id] = 0 := by
    rw [show (ν[id]) = ∫ x, id x ∂ν from rfl, hint]; simp only [id]; rw [hp]; ring
  have hs := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (X := id) (μ := ν)
    measurable_id.aemeasurable hb hc).mgf_le s
  rw [mgf, hint] at hs
  have hn : ((‖m + 2 - m‖₊ / 2) ^ 2 : NNReal) = 1 := by
    rw [show m + 2 - m = 2 by ring]
    ext; simp
  rw [hn] at hs
  simp only [id, NNReal.coe_one, one_mul] at hs
  calc ((m + 2) * Real.exp (s * m) - m * Real.exp (s * (m + 2))) / 2
      = (1 - p) * Real.exp (s * m) + p * Real.exp (s * (m + 2)) := by rw [hp]; ring
    _ ≤ _ := hs

lemma ST_cvx (m s e : ℝ) (h1 : m ≤ e) (h2 : e ≤ m + 2) :
    Real.exp (s * e) ≤ ((m + 2) * Real.exp (s * m) - m * Real.exp (s * (m + 2))) / 2 +
      (Real.exp (s * (m + 2)) - Real.exp (s * m)) / 2 * e := by
  have ht0 : 0 ≤ (e - m) / 2 := by linarith
  have ht1 : 0 ≤ 1 - (e - m) / 2 := by linarith
  have := convexOn_exp.2 (Set.mem_univ (s * m)) (Set.mem_univ (s * (m + 2))) ht1 ht0 (by ring)
  simp only [smul_eq_mul] at this
  have heq : (1 - (e - m) / 2) * (s * m) + (e - m) / 2 * (s * (m + 2)) = s * e := by ring
  rw [heq] at this
  calc Real.exp (s * e) ≤ (1 - (e - m) / 2) * Real.exp (s * m) +
        (e - m) / 2 * Real.exp (s * (m + 2)) := this
    _ = _ := by ring

lemma ST_null {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (A : Set Ω)
    (hfi : Integrable (A.indicator f) μ) (hpos : ∀ ω ∈ A, 0 < f ω)
    (h0 : ∫ ω, A.indicator f ω ∂μ = 0) : ∀ᵐ ω ∂μ, ω ∉ A := by
  have hnn : 0 ≤ᵐ[μ] A.indicator f := Filter.Eventually.of_forall (fun ω => by
    by_cases h : ω ∈ A
    · simp [h, (hpos ω h).le]
    · simp [h])
  have := (integral_eq_zero_iff_of_nonneg_ae hnn hfi).1 h0
  filter_upwards [this] with ω hω hA
  simp [Set.indicator, hA] at hω
  exact (hpos ω hA).ne' hω

lemma ST_bounds (B lam b m : ℝ) (hb : |b| ≤ B) (hm : |m| ≤ B) (hlam : 0 < lam) :
    |((m + 2) * Real.exp (lam * b * m) - m * Real.exp (lam * b * (m + 2))) / 2| ≤
        (B + 1) * Real.exp (lam * B * (B + 2)) ∧
      |(Real.exp (lam * b * (m + 2)) - Real.exp (lam * b * m)) / 2| ≤
        Real.exp (lam * B * (B + 2)) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  have hsm : |lam * b * m| ≤ lam * B * (B + 2) := by
    rw [abs_mul, abs_mul, abs_of_pos hlam]
    have : |b| * |m| ≤ B * (B + 2) := mul_le_mul hb (by linarith) (abs_nonneg _) hB
    nlinarith
  have hm2 : |m + 2| ≤ B + 2 := (abs_add_le _ _).trans (by simp; linarith)
  have hsm2 : |lam * b * (m + 2)| ≤ lam * B * (B + 2) := by
    rw [abs_mul, abs_mul, abs_of_pos hlam]
    have : |b| * |m + 2| ≤ B * (B + 2) := mul_le_mul hb hm2 (abs_nonneg _) hB
    nlinarith
  have e1 : Real.exp (lam * b * m) ≤ Real.exp (lam * B * (B + 2)) :=
    Real.exp_le_exp.2 ((le_abs_self _).trans hsm)
  have e2 : Real.exp (lam * b * (m + 2)) ≤ Real.exp (lam * B * (B + 2)) :=
    Real.exp_le_exp.2 ((le_abs_self _).trans hsm2)
  have p1 := Real.exp_pos (lam * b * m)
  have p2 := Real.exp_pos (lam * b * (m + 2))
  have pE := Real.exp_pos (lam * B * (B + 2))
  constructor
  · have : |(m + 2) * Real.exp (lam * b * m) - m * Real.exp (lam * b * (m + 2))| ≤
        (B + 2) * Real.exp (lam * B * (B + 2)) + B * Real.exp (lam * B * (B + 2)) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos p1]; exact mul_le_mul hm2 e1 p1.le (by linarith)
      · rw [abs_mul, abs_of_pos p2]; exact mul_le_mul hm e2 p2.le hB
    rw [abs_div, abs_two]; linarith
  · rw [abs_div, abs_two]
    have : |Real.exp (lam * b * (m + 2)) - Real.exp (lam * b * m)| ≤ Real.exp (lam * B * (B + 2)) :=
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    linarith

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : ℕ → MeasurableSpace Ω) (hG : ∀ n, G n ≤ mΩ)
    (hmono : Monotone G) (N : ℕ) (η b m : ℕ → Ω → ℝ) (Bd : ℝ)
    (hb : ∀ n < N, Measurable[G n] (b n)) (hbB : ∀ n < N, ∀ ω, |b n ω| ≤ Bd)
    (hm : ∀ n < N, Measurable[G n] (m n)) (hmB : ∀ n < N, ∀ ω, |m n ω| ≤ Bd)
    (hη : ∀ n < N, Measurable[G (n + 1)] (η n))
    (hrange : ∀ n < N, ∀ᵐ ω ∂μ, m n ω ≤ η n ω ∧ η n ω ≤ m n ω + 2)
    (hmean : ∀ n < N, ∀ Y : Ω → ℝ, Measurable[G n] Y → (∃ C, ∀ ω, |Y ω| ≤ C) →
      ∫ ω, Y ω * η n ω ∂μ = 0)
    (lam ℓ : ℝ) (hlam : 0 < lam) :
    μ {ω | lam / 2 * ∑ n ∈ Finset.range N, b n ω ^ 2 + ℓ / lam <
        ∑ n ∈ Finset.range N, b n ω * η n ω} ≤ ENNReal.ofReal (Real.exp (-ℓ)) := by
  set ηt : ℕ → Ω → ℝ := fun n ω => max (m n ω) (min (η n ω) (m n ω + 2)) with hηt
  have hηt_lo : ∀ n ω, m n ω ≤ ηt n ω := fun n ω => le_max_left _ _
  have hηt_hi : ∀ n ω, ηt n ω ≤ m n ω + 2 := fun n ω =>
    max_le (by linarith) (min_le_right _ _)
  have hmsucc : ∀ n < N, Measurable[G (n + 1)] (m n) := fun n hn =>
    (hm n hn).mono (hmono (Nat.le_succ n)) le_rfl
  have hηt_meas : ∀ n < N, Measurable[G (n + 1)] (ηt n) := fun n hn =>
    (hmsucc n hn).max ((hη n hn).min ((hmsucc n hn).add_const 2))
  have hηt_ae : ∀ n < N, ηt n =ᵐ[μ] η n := fun n hn => by
    filter_upwards [hrange n hn] with ω hω
    simp only [hηt]; rw [min_eq_left hω.2, max_eq_right hω.1]
  have hηt_abs : ∀ n < N, ∀ ω, |ηt n ω| ≤ Bd + 2 := by
    intro n hn ω
    have h1 := hmB n hn ω
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [hηt_lo n ω, hηt_hi n ω]
  have hmean' : ∀ n < N, ∀ Y : Ω → ℝ, Measurable[G n] Y → (∃ C, ∀ ω, |Y ω| ≤ C) →
      ∫ ω, Y ω * ηt n ω ∂μ = 0 := by
    intro n hn Y hY hYb
    rw [← hmean n hn Y hY hYb]
    apply integral_congr_ae
    filter_upwards [hηt_ae n hn] with ω hω; rw [hω]
  have hbdint : ∀ f : Ω → ℝ, Measurable f → ∀ C, (∀ ω, |f ω| ≤ C) → Integrable f μ :=
    fun f hf C hC => Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hC ω))

  have hsign : ∀ n < N, ∀ᵐ ω ∂μ, m n ω ≤ 0 ∧ 0 ≤ m n ω + 2 := by
    intro n hn
    have hmG : Measurable[G n] (m n) := hm n hn
    have hηΩ : Measurable (ηt n) := (hηt_meas n hn).mono (hG _) le_rfl
    have hηint : Integrable (ηt n) μ := hbdint _ hηΩ _ (hηt_abs n hn)
    set A1 := {ω | 0 < m n ω} with hA1
    have hA1G : MeasurableSet[G n] A1 := measurableSet_lt measurable_const hmG
    set A2 := {ω | m n ω + 2 < 0} with hA2
    have hA2G : MeasurableSet[G n] A2 := measurableSet_lt (hmG.add_const 2) measurable_const
    have n1 : ∀ᵐ ω ∂μ, ω ∉ A1 := by
      apply ST_null μ (ηt n) A1 (hηint.indicator (hG n _ hA1G))
      · intro ω hω; exact lt_of_lt_of_le hω (hηt_lo n ω)
      · have := hmean' n hn (A1.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hA1G)
          ⟨1, fun ω => by by_cases h : ω ∈ A1 <;> simp [h]⟩
        rw [← this]; congr 1; funext ω; by_cases h : ω ∈ A1 <;> simp [h]
    have n2 : ∀ᵐ ω ∂μ, ω ∉ A2 := by
      apply ST_null μ (fun ω => -ηt n ω) A2 (hηint.neg.indicator (hG n _ hA2G))
      · intro ω hω; have := hηt_hi n ω; simp only [hA2, Set.mem_setOf_eq] at hω; linarith
      · have := hmean' n hn (A2.indicator (fun _ => (-1 : ℝ))) (measurable_const.indicator hA2G)
          ⟨1, fun ω => by by_cases h : ω ∈ A2 <;> simp [h]⟩
        rw [← this]; congr 1; funext ω; by_cases h : ω ∈ A2 <;> simp [h]
    filter_upwards [n1, n2] with ω h1 h2
    simp only [hA1, hA2, Set.mem_setOf_eq, not_lt] at h1 h2
    exact ⟨h1, h2⟩
  set Z : ℕ → Ω → ℝ := fun k ω => ∑ n ∈ Finset.range k,
    (lam * b n ω * ηt n ω - lam ^ 2 * b n ω ^ 2 / 2) with hZ
  have hZmeas : ∀ k ≤ N, Measurable[G k] (Z k) := by
    intro k hk
    apply Finset.measurable_fun_sum
    intro n hnk
    have hn : n < k := Finset.mem_range.1 hnk
    have hnN : n < N := lt_of_lt_of_le hn hk
    have hbk : Measurable[G k] (b n) := (hb n hnN).mono (hmono hn.le) le_rfl
    have hηk : Measurable[G k] (ηt n) :=
      (hηt_meas n hnN).mono (hmono (Nat.succ_le_of_lt hn)) le_rfl
    exact ((measurable_const.mul hbk).mul hηk).sub
      ((measurable_const.mul (hbk.pow_const 2)).div_const 2)
  set D : ℝ := lam * Bd * (Bd + 2) with hD
  have hterm : ∀ n < N, ∀ ω, lam * b n ω * ηt n ω - lam ^ 2 * b n ω ^ 2 / 2 ≤ D := by
    intro n hn ω
    have hBd0 : 0 ≤ Bd := (abs_nonneg _).trans (hbB n hn ω)
    have h1 : |b n ω * ηt n ω| ≤ Bd * (Bd + 2) := by
      rw [abs_mul]; exact mul_le_mul (hbB n hn ω) (hηt_abs n hn ω) (abs_nonneg _) hBd0
    have h2 : b n ω * ηt n ω ≤ Bd * (Bd + 2) := (le_abs_self _).trans h1
    have h3 : 0 ≤ lam ^ 2 * b n ω ^ 2 / 2 := by positivity
    have h4 : lam * (b n ω * ηt n ω) ≤ lam * (Bd * (Bd + 2)) :=
      mul_le_mul_of_nonneg_left h2 hlam.le
    have e : lam * b n ω * ηt n ω = lam * (b n ω * ηt n ω) := by ring
    rw [e, hD]; nlinarith
  have hZle : ∀ k ≤ N, ∀ ω, Z k ω ≤ k * D := by
    intro k hk ω
    calc Z k ω ≤ ∑ n ∈ Finset.range k, D := Finset.sum_le_sum (fun n hn =>
          hterm n (lt_of_lt_of_le (Finset.mem_range.1 hn) hk) ω)
      _ = k * D := by simp
  have hexpZ : ∀ k ≤ N, ∀ ω, |Real.exp (Z k ω)| ≤ Real.exp (k * D) := by
    intro k hk ω
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (hZle k hk ω)
  have hstep : ∀ k < N, ∫ ω, Real.exp (Z (k + 1) ω) ∂μ ≤ ∫ ω, Real.exp (Z k ω) ∂μ := by
    intro k hk
    have hZk : Measurable[G k] (Z k) := hZmeas k hk.le
    have hbk : Measurable[G k] (b k) := hb k hk
    have hmk : Measurable[G k] (m k) := hm k hk
    have hZΩ : Measurable (Z k) := hZk.mono (hG k) le_rfl
    have hbΩ : Measurable (b k) := hbk.mono (hG k) le_rfl
    have hmΩ : Measurable (m k) := hmk.mono (hG k) le_rfl
    have hηΩ : Measurable (ηt k) := (hηt_meas k hk).mono (hG _) le_rfl
    set E := Real.exp (lam * Bd * (Bd + 2)) with hE
    set al : Ω → ℝ := fun ω => ((m k ω + 2) * Real.exp (lam * b k ω * m k ω) -
      m k ω * Real.exp (lam * b k ω * (m k ω + 2))) / 2 with hal
    set be : Ω → ℝ := fun ω => (Real.exp (lam * b k ω * (m k ω + 2)) -
      Real.exp (lam * b k ω * m k ω)) / 2 with hbe
    have halG : Measurable[G k] al := by
      simp only [hal]
      exact ((((hmk.add_const 2).mul ((measurable_const.mul hbk).mul hmk).exp)).sub
        (hmk.mul ((measurable_const.mul hbk).mul (hmk.add_const 2)).exp)).div_const 2
    have hbeG : Measurable[G k] be := by
      simp only [hbe]
      exact ((((measurable_const.mul hbk).mul (hmk.add_const 2)).exp).sub
        ((measurable_const.mul hbk).mul hmk).exp).div_const 2
    have hgG : Measurable[G k] (fun ω => Real.exp (-(lam * b k ω) ^ 2 / 2)) :=
      (((measurable_const.mul hbk).pow_const 2).neg.div_const 2).exp
    have hab : ∀ ω, |al ω| ≤ (Bd + 1) * E ∧ |be ω| ≤ E := fun ω =>
      ST_bounds Bd lam (b k ω) (m k ω) (hbB k hk ω) (hmB k hk ω) hlam
    have hg1 : ∀ ω, |Real.exp (-(lam * b k ω) ^ 2 / 2)| ≤ 1 := fun ω => by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have := sq_nonneg (lam * b k ω); linarith
    set Y : Ω → ℝ := fun ω => Real.exp (Z k ω) * Real.exp (-(lam * b k ω) ^ 2 / 2) * be ω
      with hY
    have hYG : Measurable[G k] Y := (hZk.exp.mul hgG).mul hbeG
    have hYb : ∀ ω, |Y ω| ≤ Real.exp (k * D) * 1 * E := by
      intro ω
      simp only [hY, abs_mul]
      exact mul_le_mul (mul_le_mul (hexpZ k hk.le ω) (hg1 ω) (abs_nonneg _) (by positivity))
        (hab ω).2 (abs_nonneg _) (by positivity)
    set F1 : Ω → ℝ := fun ω => Real.exp (Z k ω) * Real.exp (-(lam * b k ω) ^ 2 / 2) * al ω
      with hF1
    have hF1Ω : Measurable F1 := ((hZk.exp.mul hgG).mul halG).mono (hG k) le_rfl
    have hF1b : ∀ ω, |F1 ω| ≤ Real.exp (k * D) * 1 * ((Bd + 1) * E) := by
      intro ω
      simp only [hF1, abs_mul]
      exact mul_le_mul (mul_le_mul (hexpZ k hk.le ω) (hg1 ω) (abs_nonneg _) (by positivity))
        (hab ω).1 (abs_nonneg _) (by positivity)
    have hF1i : Integrable F1 μ := hbdint _ hF1Ω _ hF1b
    have hBd0 : 0 ≤ Bd := (abs_nonneg _).trans (hbB k hk (Classical.choice (by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := measure_univ (μ := μ)
      simp [Set.univ_eq_empty_iff.2 hne] at this)))
    have hF2i : Integrable (fun ω => Y ω * ηt k ω) μ := by
      refine hbdint _ ((hYG.mono (hG k) le_rfl).mul hηΩ) (Real.exp (k * D) * 1 * E * (Bd + 2))
        (fun ω => ?_)
      rw [abs_mul]
      exact mul_le_mul (hYb ω) (hηt_abs k hk ω) (abs_nonneg _) (by positivity)
    have hZ1Ω : Measurable (Z (k + 1)) := (hZmeas (k + 1) hk).mono (hG _) le_rfl
    have hZ1i : Integrable (fun ω => Real.exp (Z (k + 1) ω)) μ :=
      hbdint _ hZ1Ω.exp _ (hexpZ (k + 1) hk)
    have hZki : Integrable (fun ω => Real.exp (Z k ω)) μ := hbdint _ hZΩ.exp _ (hexpZ k hk.le)
    have hpt : ∀ ω, Real.exp (Z (k + 1) ω) ≤ F1 ω + Y ω * ηt k ω := by
      intro ω
      have hZs : Z (k + 1) ω = Z k ω + (-(lam * b k ω) ^ 2 / 2) + lam * b k ω * ηt k ω := by
        simp only [hZ, Finset.sum_range_succ]; ring
      rw [hZs, Real.exp_add, Real.exp_add]
      have hc := ST_cvx (m k ω) (lam * b k ω) (ηt k ω) (hηt_lo k ω) (hηt_hi k ω)
      have hpos : 0 ≤ Real.exp (Z k ω) * Real.exp (-(lam * b k ω) ^ 2 / 2) := by positivity
      calc Real.exp (Z k ω) * Real.exp (-(lam * b k ω) ^ 2 / 2) *
            Real.exp (lam * b k ω * ηt k ω)
          ≤ Real.exp (Z k ω) * Real.exp (-(lam * b k ω) ^ 2 / 2) *
            (al ω + be ω * ηt k ω) := mul_le_mul_of_nonneg_left hc hpos
        _ = F1 ω + Y ω * ηt k ω := by simp only [hF1, hY]; ring
    have hF1le : F1 ≤ᵐ[μ] fun ω => Real.exp (Z k ω) := by
      filter_upwards [hsign k hk] with ω hω
      have hh := ST_hoeff (m k ω) (lam * b k ω) hω.1 hω.2
      have h1 : Real.exp (-(lam * b k ω) ^ 2 / 2) * al ω ≤ 1 := by
        have : Real.exp (-(lam * b k ω) ^ 2 / 2) * Real.exp ((lam * b k ω) ^ 2 / 2) = 1 := by
          rw [← Real.exp_add, show -(lam * b k ω) ^ 2 / 2 + (lam * b k ω) ^ 2 / 2 = 0 by ring,
            Real.exp_zero]
        rw [← this]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        simp only [hal]
        convert hh using 2 <;> ring_nf
      have hpos := Real.exp_pos (Z k ω)
      show F1 ω ≤ Real.exp (Z k ω)
      simp only [hF1]
      calc Real.exp (Z k ω) * Real.exp (-(lam * b k ω) ^ 2 / 2) * al ω
          = Real.exp (Z k ω) * (Real.exp (-(lam * b k ω) ^ 2 / 2) * al ω) := by ring
        _ ≤ Real.exp (Z k ω) * 1 := mul_le_mul_of_nonneg_left h1 hpos.le
        _ = Real.exp (Z k ω) := mul_one _
    calc ∫ ω, Real.exp (Z (k + 1) ω) ∂μ ≤ ∫ ω, (F1 ω + Y ω * ηt k ω) ∂μ :=
          integral_mono hZ1i (hF1i.add hF2i) hpt
      _ = ∫ ω, F1 ω ∂μ + ∫ ω, Y ω * ηt k ω ∂μ := integral_add hF1i hF2i
      _ = ∫ ω, F1 ω ∂μ := by
          rw [hmean' k hk Y hYG ⟨_, hYb⟩, add_zero]
      _ ≤ ∫ ω, Real.exp (Z k ω) ∂μ := integral_mono_ae hF1i hZki hF1le
  have hint1 : ∀ k ≤ N, ∫ ω, Real.exp (Z k ω) ∂μ ≤ 1 := by
    intro k
    induction k with
    | zero => intro _; simp [hZ]
    | succ k ih => intro hk; exact (hstep k (by omega)).trans (ih (by omega))
  have hWN := hint1 N le_rfl
  have hZNΩ : Measurable (Z N) := (hZmeas N le_rfl).mono (hG _) le_rfl
  have hWi : Integrable (fun ω => Real.exp (Z N ω)) μ := by
    by_cases hN : N = 0
    · subst hN; simp [hZ]
    · exact Integrable.of_bound hZNΩ.exp.aestronglyMeasurable _
        (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hexpZ N le_rfl ω))
  have hall : ∀ᵐ ω ∂μ, ∀ n, n < N → ηt n ω = η n ω := by
    rw [ae_all_iff]; intro n
    by_cases hn : n < N
    · filter_upwards [hηt_ae n hn] with ω hω _ using hω
    · exact ae_of_all _ (fun ω h => absurd h hn)
  have hsub : ∀ᵐ ω ∂μ, lam / 2 * ∑ n ∈ Finset.range N, b n ω ^ 2 + ℓ / lam <
        ∑ n ∈ Finset.range N, b n ω * η n ω → Real.exp ℓ ≤ Real.exp (Z N ω) := by
    filter_upwards [hall] with ω hω hE
    have hsum : ∑ n ∈ Finset.range N, b n ω * η n ω = ∑ n ∈ Finset.range N, b n ω * ηt n ω :=
      Finset.sum_congr rfl (fun n hn => by rw [hω n (Finset.mem_range.1 hn)])
    have hZN : Z N ω = lam * ∑ n ∈ Finset.range N, b n ω * ηt n ω -
        lam ^ 2 / 2 * ∑ n ∈ Finset.range N, b n ω ^ 2 := by
      simp only [hZ]
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
    rw [hsum] at hE
    apply Real.exp_le_exp.2
    rw [hZN]
    have h1 := mul_lt_mul_of_pos_left hE hlam
    have h2 : lam * (lam / 2 * ∑ n ∈ Finset.range N, b n ω ^ 2 + ℓ / lam) =
        lam ^ 2 / 2 * ∑ n ∈ Finset.range N, b n ω ^ 2 + ℓ := by
      field_simp
    linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ (fun ω => (Real.exp_pos (Z N ω)).le)) hWi (Real.exp ℓ)
  have hreal : μ.real {ω | Real.exp ℓ ≤ Real.exp (Z N ω)} ≤ Real.exp (-ℓ) := by
    have hpos := Real.exp_pos ℓ
    have he : Real.exp (-ℓ) = 1 / Real.exp ℓ := by rw [Real.exp_neg]; ring
    rw [he, le_div_iff₀ hpos]
    linarith
  calc μ _ ≤ μ {ω | Real.exp ℓ ≤ Real.exp (Z N ω)} := measure_mono_ae (hsub.mono (fun ω h => h))
    _ = ENNReal.ofReal (μ.real {ω | Real.exp ℓ ≤ Real.exp (Z N ω)}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-ℓ)) := ENNReal.ofReal_le_ofReal hreal
