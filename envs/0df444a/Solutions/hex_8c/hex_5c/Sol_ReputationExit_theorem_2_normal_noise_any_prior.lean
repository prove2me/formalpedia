-- Prove2me | solution 1 for ReputationExit.theorem_2_normal_noise_any_prior
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:38:44.009787+00:00
-- url     : https://prove2.me/submissions/c4259417-d6cc-4e54-a7d5-880b1a5de9ae

import Theorems.hex_a5.hex_65.Thm_ReputationExit_theorem_2_smooth_noise

set_option autoImplicit false

namespace ReputationExit.T2GNAux

open MeasureTheory Set Filter Topology

noncomputable section

def qG (e : ℝ) : ℝ := Real.exp (-(e ^ 2) / 2) / Real.sqrt (2 * Real.pi)

def qG' (e : ℝ) : ℝ := -e * qG e

lemma sq2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)

lemma one_le_sq2pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])

lemma qG_hasDeriv (e : ℝ) : HasDerivAt qG (qG' e) e := by
  unfold qG' qG
  have h1 : HasDerivAt (fun e : ℝ => -(e ^ 2) / 2) (-e) e := by
    have h := (hasDerivAt_pow 2 e).const_mul (-1 / 2 : ℝ)
    have hf : (fun e : ℝ => -(e ^ 2) / 2) = fun x => (-1 / 2 : ℝ) * x ^ 2 := by funext x; ring
    rw [hf]; exact h.congr_deriv (by norm_num; ring)
  exact (h1.exp.div_const (Real.sqrt (2 * Real.pi))).congr_deriv (by ring)

/-- `(1 + e²)² (1 + |e|) ≤ 432 exp(e²/2)`. -/
lemma poly_le_exp (e : ℝ) : (1 + e ^ 2) ^ 2 * (1 + |e|) ≤ 432 * Real.exp (e ^ 2 / 2) := by
  set t := e ^ 2 / 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 : (1 + t / 3) ^ 3 ≤ Real.exp t := by
    have := Real.add_one_le_exp (t / 3)
    have h2 : (t / 3 + 1) ^ 3 ≤ Real.exp (t / 3) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    rw [← Real.exp_nat_mul] at h2
    have e3 : ((3 : ℕ) : ℝ) * (t / 3) = t := by push_cast; ring
    rw [e3] at h2
    linarith [show (1 + t / 3) ^ 3 = (t / 3 + 1) ^ 3 by ring]
  have habs : |e| ≤ 1 + e ^ 2 := by
    rcases le_total 0 e with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  have he2 : e ^ 2 = 2 * t := by rw [ht]; ring
  have hA : (1 + e ^ 2) ^ 2 * (1 + |e|) ≤ 2 * (1 + 2 * t) ^ 3 := by
    rw [← he2]
    have h0 : 0 ≤ (1 + e ^ 2) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left (show 1 + |e| ≤ 2 * (1 + e ^ 2) by linarith) h0
    nlinarith
  have hB : (1 + 2 * t) ^ 3 ≤ 216 * (1 + t / 3) ^ 3 := by
    have : 1 + 2 * t ≤ 6 * (1 + t / 3) := by linarith
    have h3 := pow_le_pow_left₀ (by positivity) this 3
    nlinarith
  nlinarith

lemma qG_decay (e : ℝ) : qG e * (1 + e ^ 2) ^ 2 ≤ 432 := by
  have hp := poly_le_exp e
  have hx : Real.exp (e ^ 2 / 2) * Real.exp (-(e ^ 2) / 2) = 1 := by
    rw [← Real.exp_add]; simp [show e ^ 2 / 2 + -e ^ 2 / 2 = 0 by ring]
  have hq : qG e ≤ Real.exp (-(e ^ 2) / 2) := by
    unfold qG; rw [div_le_iff₀ sq2pi_pos]
    have := Real.exp_pos (-(e ^ 2) / 2)
    nlinarith [one_le_sq2pi]
  have hq0 : 0 ≤ qG e := div_nonneg (Real.exp_pos _).le sq2pi_pos.le
  have hE := Real.exp_pos (-(e ^ 2) / 2)
  have h1 : (1 + e ^ 2) ^ 2 ≤ (1 + e ^ 2) ^ 2 * (1 + |e|) := by
    have : 0 ≤ (1 + e ^ 2) ^ 2 * |e| := by positivity
    nlinarith
  calc qG e * (1 + e ^ 2) ^ 2 ≤ Real.exp (-(e ^ 2) / 2) * (432 * Real.exp (e ^ 2 / 2)) :=
        mul_le_mul hq (h1.trans hp) (by positivity) hE.le
    _ = 432 := by rw [mul_comm, mul_assoc, hx, mul_one]

lemma qG'_decay (e : ℝ) : |qG' e| * (1 + e ^ 2) ^ 2 ≤ 432 := by
  have hp := poly_le_exp e
  have hx : Real.exp (e ^ 2 / 2) * Real.exp (-(e ^ 2) / 2) = 1 := by
    rw [← Real.exp_add]; simp [show e ^ 2 / 2 + -e ^ 2 / 2 = 0 by ring]
  have hq : qG e ≤ Real.exp (-(e ^ 2) / 2) := by
    unfold qG; rw [div_le_iff₀ sq2pi_pos]
    have := Real.exp_pos (-(e ^ 2) / 2)
    nlinarith [one_le_sq2pi]
  have hq0 : 0 ≤ qG e := div_nonneg (Real.exp_pos _).le sq2pi_pos.le
  have hE := Real.exp_pos (-(e ^ 2) / 2)
  have e1 : |qG' e| = |e| * qG e := by
    unfold qG'; rw [abs_mul, abs_neg, abs_of_nonneg hq0]
  rw [e1]
  have h1 : |e| * (1 + e ^ 2) ^ 2 ≤ (1 + e ^ 2) ^ 2 * (1 + |e|) := by
    have : 0 ≤ (1 + e ^ 2) ^ 2 := by positivity
    nlinarith
  calc |e| * qG e * (1 + e ^ 2) ^ 2 = qG e * (|e| * (1 + e ^ 2) ^ 2) := by ring
    _ ≤ Real.exp (-(e ^ 2) / 2) * (432 * Real.exp (e ^ 2 / 2)) :=
        mul_le_mul hq (h1.trans hp) (by positivity) hE.le
    _ = 432 := by rw [mul_comm, mul_assoc, hx, mul_one]

theorem main (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ,
          fun e => Real.exp (-(e ^ 2) / 2) / Real.sqrt (2 * Real.pi)⟩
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
    (fun e => Real.exp (-(e ^ 2) / 2) / Real.sqrt (2 * Real.pi)) mu cstar hκ hcstar P qG'
    qG_hasDeriv 432 qG_decay qG'_decay

end

end ReputationExit.T2GNAux

open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ) :
    ∀ η > 0, ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ,
          fun e => Real.exp (-(e ^ 2) / 2) / Real.sqrt (2 * Real.pi)⟩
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
  ReputationExit.T2GNAux.main cmax hcmax kappa mu cstar hκ hcstar P
