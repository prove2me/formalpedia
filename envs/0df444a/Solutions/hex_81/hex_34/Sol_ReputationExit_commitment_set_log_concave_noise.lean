-- Prove2me | solution 1 for ReputationExit.commitment_set_log_concave_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:45:02.610888+00:00
-- url     : https://prove2.me/submissions/39f6f7b7-581d-4e8f-95e7-73ecd0bb3607

import Theorems.hex_5d.hex_33.Thm_ReputationExit_commitment_set_nonempty_regular
import Theorems.hex_00.hex_b6.Thm_ReputationExit_cstar_zero_maximizes_limit_value
import Theorems.hex_5b.hex_7a.Thm_ReputationExit_c1_prior_regular
import Theorems.hex_5e.hex_f7.Thm_ReputationExit_assumption_3_log_concave_noise

set_option autoImplicit false

open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (q q' : ℝ → ℝ) (Q Q' : ℝ) (hqc : Continuous q) (hqpos : ∀ e, 0 < q e)
    (hqle : ∀ e, q e ≤ Q) (hqi : Integrable q) (hq1 : ∫ e, q e = 1) (hqs : ∀ e, q (-e) = q e)
    (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'c : Continuous q') (hq'le : ∀ e, |q' e| ≤ Q')
    (hmlr : ∀ u1 u2 d : ℝ, u1 ≤ u2 → 0 ≤ d → q (u2 + d) * q u1 ≤ q (u1 + d) * q u2)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa p : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hp : ContDiff ℝ 1 p) (M : ℝ) (hM : ∀ x, |deriv p x| ≤ M) (hpos : ∀ θ, 0 < p θ)
    (hbdd : BddAbove (Set.range p)) (hint : Integrable p) (hone : ∫ θ, p θ = 1)
    (hsymm : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (hvar : Integrable (fun θ => (θ - mu) ^ 2 * p θ)) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, p, q⟩
    (∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.commitmentSet ς).Nonempty) ∧
      G.cstarZero.Nonempty ∧
      ∀ c ∈ G.cstarZero, ∀ c' ∈ Set.Icc 0 cmax,
        (∫ θ in Set.Ici (1 / (1 + c')), p θ) * (1 - kappa c') /
            (1 - ∫ θ in Set.Ici (1 / (1 + c')), p θ) ≤
          (∫ θ in Set.Ici (1 / (1 + c)), p θ) * (1 - kappa c) /
            (1 - ∫ θ in Set.Ici (1 / (1 + c)), p θ) := by
  intro G
  have hA3 : ∀ ς ∈ Set.Ioo (0 : ℝ) 1, G.Assumption3 ς := fun ς hς =>
    (assumption_3_log_concave_noise q q' Q Q' hqc hqpos hqle hqi hq1 hqs hqd hq'c hq'le hmlr
      cmax hcmax kappa p mu ς hς.1).2
      ⟨hp.differentiable one_ne_zero, hpos, hbdd, hint, hone, hsymm, hmu⟩
  have hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t| :=
    ⟨M, (c1_prior_regular p hp hM (hpos 0)).1⟩
  have hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ :=
    fun θ _ => ⟨_, (c1_prior_regular p hp hM (hpos θ)).2⟩
  obtain ⟨h1, h2⟩ := commitment_set_nonempty_regular G hκ hκ' hLip hdiff 1 one_pos hA3 hvar
  exact ⟨h1, h2, cstar_zero_maximizes_limit_value G hκ 1 one_pos hA3⟩

