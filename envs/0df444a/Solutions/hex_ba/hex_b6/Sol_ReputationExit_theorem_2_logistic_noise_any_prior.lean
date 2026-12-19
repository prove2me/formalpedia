-- Prove2me | solution 1 for ReputationExit.theorem_2_logistic_noise_any_prior
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:42:32.735954+00:00
-- url     : https://prove2.me/submissions/980d9ce2-a5a8-42c1-822f-75b2f13220f9

import Theorems.hex_a5.hex_65.Thm_ReputationExit_theorem_2_smooth_noise

set_option autoImplicit false

namespace ReputationExit.T2LNAux

open MeasureTheory Set Filter Topology
open Real (cosh sinh cosh_pos sinh_lt_cosh sinh_neg cosh_neg cosh_eq)

noncomputable section

def qL (e : ℝ) : ℝ := 1 / (4 * cosh (e / 2) ^ 2)

lemma den_pos (e : ℝ) : 0 < 4 * cosh (e / 2) ^ 2 := by have := cosh_pos (e / 2); positivity

def qL' (e : ℝ) : ℝ := -(4 * (2 * cosh (e / 2) * (sinh (e / 2) * (1 / 2)))) /
  (4 * cosh (e / 2) ^ 2) ^ 2

lemma qL_hasDeriv (e : ℝ) : HasDerivAt qL (qL' e) e := by
  have h1 : HasDerivAt (fun e : ℝ => e / 2) (1 / 2) e := by
    simpa using (hasDerivAt_id e).div_const 2
  have h2 : HasDerivAt (fun e : ℝ => cosh (e / 2)) (sinh (e / 2) * (1 / 2)) e := h1.cosh
  have h3 : HasDerivAt (fun e : ℝ => 4 * cosh (e / 2) ^ 2)
      (4 * (2 * cosh (e / 2) * (sinh (e / 2) * (1 / 2)))) e := by
    have := (h2.pow 2).const_mul 4
    simpa [pow_one, Nat.cast_ofNat] using this
  have := h3.inv (den_pos e).ne'
  have hq : qL = fun e => (4 * cosh (e / 2) ^ 2)⁻¹ := funext fun e => one_div _
  rw [hq]; exact this

lemma qL'_le (e : ℝ) : |qL' e| ≤ qL e := by
  unfold qL' qL
  have hc := cosh_pos (e / 2)
  have hs : |sinh (e / 2)| ≤ cosh (e / 2) := by
    rw [abs_le]; constructor
    · have := sinh_lt_cosh (x := -(e / 2)); rw [sinh_neg, cosh_neg] at this; linarith
    · exact (sinh_lt_cosh _).le
  have e1 : -(4 * (2 * cosh (e / 2) * (sinh (e / 2) * (1 / 2)))) / (4 * cosh (e / 2) ^ 2) ^ 2 =
      -(sinh (e / 2) / cosh (e / 2)) * (1 / (4 * cosh (e / 2) ^ 2)) := by
    field_simp
    try ring
  rw [e1, abs_mul, abs_neg, abs_div, abs_of_pos hc, abs_of_pos (one_div_pos.2 (den_pos e))]
  have : |sinh (e / 2)| / cosh (e / 2) ≤ 1 := (div_le_one hc).2 hs
  have h0 : 0 < 1 / (4 * cosh (e / 2) ^ 2) := by have := den_pos e; positivity
  nlinarith

lemma exp_abs_le (e : ℝ) : Real.exp |e| ≤ 4 * cosh (e / 2) ^ 2 := by
  have hc : Real.exp (|e| / 2) ≤ 2 * cosh (e / 2) := by
    rw [Real.cosh_eq]
    rcases le_total 0 e with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(e / 2))]
    · rw [abs_of_nonpos h]
      have : -e / 2 = -(e / 2) := by ring
      rw [this]; linarith [Real.exp_pos (e / 2)]
  have h2 : Real.exp (|e| / 2) ^ 2 ≤ (2 * cosh (e / 2)) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hc 2
  rw [← Real.exp_nat_mul] at h2
  have e3 : ((2 : ℕ) : ℝ) * (|e| / 2) = |e| := by push_cast; ring
  rw [e3] at h2
  nlinarith

lemma poly_le_exp (e : ℝ) : (1 + e ^ 2) ^ 2 ≤ 256 * Real.exp |e| := by
  set s := |e| with hs
  have hs0 : 0 ≤ s := abs_nonneg e
  have he : e ^ 2 = s ^ 2 := (sq_abs e).symm
  have h1 : (1 + s / 4) ^ 4 ≤ Real.exp s := by
    have := Real.add_one_le_exp (s / 4)
    have h2 : (s / 4 + 1) ^ 4 ≤ Real.exp (s / 4) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
    rw [← Real.exp_nat_mul] at h2
    have e4 : ((4 : ℕ) : ℝ) * (s / 4) = s := by push_cast; ring
    rw [e4] at h2
    linarith [show (1 + s / 4) ^ 4 = (s / 4 + 1) ^ 4 by ring]
  have h3 : (1 + e ^ 2) ^ 2 ≤ (1 + s) ^ 4 := by
    rw [he]
    have : 1 + s ^ 2 ≤ (1 + s) ^ 2 := by nlinarith
    have := pow_le_pow_left₀ (by positivity) this 2
    rw [← pow_mul] at this; exact this
  have h4 : (1 + s) ^ 4 ≤ 256 * (1 + s / 4) ^ 4 := by
    have : 1 + s ≤ 4 * (1 + s / 4) := by linarith
    have h5 := pow_le_pow_left₀ (by positivity) this 4
    rw [mul_pow] at h5; norm_num at h5; linarith
  linarith

lemma qL_decay (e : ℝ) : qL e * (1 + e ^ 2) ^ 2 ≤ 256 := by
  unfold qL
  have hd := den_pos e
  rw [one_div_mul_eq_div, div_le_iff₀ hd]
  have := poly_le_exp e
  have := exp_abs_le e
  linarith

lemma qL'_decay (e : ℝ) : |qL' e| * (1 + e ^ 2) ^ 2 ≤ 256 :=
  (mul_le_mul_of_nonneg_right (qL'_le e) (by positivity)).trans (qL_decay e)

theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ,
          fun e => 1 / (4 * Real.cosh (e / 2) ^ 2)⟩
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
    (fun e => 1 / (4 * Real.cosh (e / 2) ^ 2)) mu cstar hκ hcstar P qL'
    qL_hasDeriv 256 qL_decay qL'_decay

end

end ReputationExit.T2LNAux

open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ,
          fun e => 1 / (4 * Real.cosh (e / 2) ^ 2)⟩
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
  ReputationExit.T2LNAux.main cmax hcmax kappa mu cstar hκ hcstar P
