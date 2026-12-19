-- Prove2me | solution 1 for ReputationExit.theorem_2_student_t3_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:30:29.406598+00:00
-- url     : https://prove2.me/submissions/84889bfd-8aea-4618-8a92-590cb20d556e

import Theorems.hex_a5.hex_65.Thm_ReputationExit_theorem_2_smooth_noise

set_option autoImplicit false

namespace ReputationExit.T2T3Aux

open MeasureTheory Set Filter Topology

noncomputable section

section
variable {a : ℝ} (ha : 0 < a)

/-- Scaled Student-t density with three degrees of freedom. -/
def qT (a e : ℝ) : ℝ := 2 * a * Real.sqrt a / (Real.pi * (a + e ^ 2) ^ 2)

def qT' (a e : ℝ) : ℝ := -(2 * a * Real.sqrt a * (Real.pi * (2 * (a + e ^ 2) * (2 * e)))) /
  (Real.pi * (a + e ^ 2) ^ 2) ^ 2

include ha in
lemma den_pos (e : ℝ) : 0 < Real.pi * (a + e ^ 2) ^ 2 := by
  have := Real.pi_pos; positivity

include ha in
lemma qT_hasDeriv (e : ℝ) : HasDerivAt (qT a) (qT' a e) e := by
  have h1 : HasDerivAt (fun e : ℝ => Real.pi * (a + e ^ 2) ^ 2)
      (Real.pi * (2 * (a + e ^ 2) * (2 * e))) e := by
    have h0 : HasDerivAt (fun e : ℝ => a + e ^ 2) (2 * e) e := by
      simpa using (hasDerivAt_pow 2 e).const_add a
    have := (h0.pow 2).const_mul Real.pi
    simpa [pow_one, Nat.cast_ofNat] using this
  have := h1.inv (den_pos ha e).ne'
  have h2 := this.const_mul (2 * a * Real.sqrt a)
  have e1 : qT a = fun e => 2 * a * Real.sqrt a * (Real.pi * (a + e ^ 2) ^ 2)⁻¹ := by
    funext e; unfold qT; rw [div_eq_mul_inv]
  rw [e1]
  refine h2.congr_deriv ?_
  unfold qT'; ring

include ha in
/-- `min(a,1) (1+e^2) ≤ a+e^2`. -/
lemma base_ge (e : ℝ) : min a 1 * (1 + e ^ 2) ≤ a + e ^ 2 := by
  have h1 : min a 1 ≤ a := min_le_left _ _
  have h2 : min a 1 ≤ 1 := min_le_right _ _
  have h3 : 0 < min a 1 := lt_min ha one_pos
  nlinarith [sq_nonneg e]

include ha in
lemma qT_decay (e : ℝ) :
    qT a e * (1 + e ^ 2) ^ 2 ≤ 2 * a * Real.sqrt a / (Real.pi * min a 1 ^ 2) := by
  have hm : 0 < min a 1 := lt_min ha one_pos
  have hb := base_ge ha e
  have hpi := Real.pi_pos
  have hs : 0 ≤ 2 * a * Real.sqrt a := by positivity
  unfold qT
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (den_pos ha e) (by positivity)]
  have h1 : (min a 1 * (1 + e ^ 2)) ^ 2 ≤ (a + e ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hb 2
  have h2 : 2 * a * Real.sqrt a * (1 + e ^ 2) ^ 2 * (Real.pi * min a 1 ^ 2) =
      2 * a * Real.sqrt a * Real.pi * (min a 1 * (1 + e ^ 2)) ^ 2 := by ring
  rw [h2]
  have h3 : 2 * a * Real.sqrt a * Real.pi * (min a 1 * (1 + e ^ 2)) ^ 2 ≤
      2 * a * Real.sqrt a * Real.pi * (a + e ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

include ha in
lemma qT'_decay (e : ℝ) :
    |qT' a e| * (1 + e ^ 2) ^ 2 ≤ 8 * a * Real.sqrt a / (Real.pi * min a 1 ^ 3) := by
  have hm : 0 < min a 1 := lt_min ha one_pos
  have hb := base_ge ha e
  have hpi := Real.pi_pos
  have hd : 0 < a + e ^ 2 := by positivity
  have e1 : qT' a e = -(8 * a * Real.sqrt a * e) / (Real.pi * (a + e ^ 2) ^ 3) := by
    unfold qT'; field_simp; ring
  rw [e1, abs_div, abs_neg, abs_of_pos (by positivity : 0 < Real.pi * (a + e ^ 2) ^ 3),
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * a * Real.sqrt a)]
  have habs : |e| ≤ 1 + e ^ 2 := by
    rcases le_total 0 e with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (min a 1 * (1 + e ^ 2)) ^ 3 ≤ (a + e ^ 2) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hb 3
  have hK : 0 ≤ 8 * a * Real.sqrt a * Real.pi := by positivity
  have h2 : 8 * a * Real.sqrt a * |e| * (1 + e ^ 2) ^ 2 * (Real.pi * min a 1 ^ 3) ≤
      8 * a * Real.sqrt a * Real.pi * (min a 1 * (1 + e ^ 2)) ^ 3 := by
    have : |e| * (1 + e ^ 2) ^ 2 * min a 1 ^ 3 ≤ (min a 1 * (1 + e ^ 2)) ^ 3 := by
      have h4 : |e| * (1 + e ^ 2) ^ 2 ≤ (1 + e ^ 2) ^ 3 := by
        have := mul_le_mul_of_nonneg_right habs (show 0 ≤ (1 + e ^ 2) ^ 2 by positivity)
        nlinarith
      have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ min a 1 ^ 3 by positivity)
      nlinarith
    have := mul_le_mul_of_nonneg_left this hK
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h1 hK
  nlinarith

end

theorem main (a : ℝ) (ha : 0 < a) (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ,
          fun e => 2 * a * Real.sqrt a / (Real.pi * (a + e ^ 2) ^ 2)⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.lowerMarkov cs 1 p0 = E.upperStackelberg 1 ∧
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) ∧
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η) :=
  ReputationExit.theorem_2_smooth_noise cmax hcmax kappa
    (fun e => 2 * a * Real.sqrt a / (Real.pi * (a + e ^ 2) ^ 2)) mu cstar hκ hcstar P (qT' a)
    (qT_hasDeriv ha) (max (2 * a * Real.sqrt a / (Real.pi * min a 1 ^ 2))
      (8 * a * Real.sqrt a / (Real.pi * min a 1 ^ 3)))
    (fun e => (qT_decay ha e).trans (le_max_left _ _))
    (fun e => (qT'_decay ha e).trans (le_max_right _ _))

end

end ReputationExit.T2T3Aux

open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (a : ℝ) (ha : 0 < a) (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ,
          fun e => 2 * a * Real.sqrt a / (Real.pi * (a + e ^ 2) ^ 2)⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        let E := G.toEnv ς {0, cstar} (by simp)
        let cs : E.C := ⟨cstar, by simp [E, RegimeGame.toEnv]⟩
        ∀ p0 ∈ Set.Ioo (0 : ℝ) 1,
          (1 / (1 + cstar) < mu →
            (E.markovPayoffs cs 1 p0).Nonempty ∧
            E.lowerMarkov cs 1 p0 = E.upperStackelberg 1 ∧
            (E.resp (PMF.pure cs)).Nonempty ∧ ∀ π ∈ E.resp (PMF.pure cs), 1 - η < E.surv π cs) ∧
          (mu < 1 / (1 + cstar) →
            (E.seqPayoffs cs 1 p0).Nonempty ∧ (E.markovPayoffs cs 1 p0).Nonempty ∧
            max (E.lowerSeq cs 1 p0) (E.upperMarkov cs 1 p0) < η) :=
  ReputationExit.T2T3Aux.main a ha cmax hcmax kappa mu cstar hκ hcstar P
