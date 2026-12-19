-- Prove2me | solution 1 for ReputationExit.proposition_5_gaussian_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:33:43.756557+00:00
-- url     : https://prove2.me/submissions/877b2d49-42b3-4b0c-8223-39507b8c9155

import Theorems.hex_75.hex_5f.Thm_ReputationExit_proposition_5_v2_c1_prior
import Theorems.hex_7f.hex_81.Thm_ReputationExit_assumption_3_gaussian_noise

set_option autoImplicit false

open MeasureTheory Set ReputationExit in
theorem solution (cmax : ℝ) (hcmax : 0 < cmax) (kappa p : ℝ → ℝ) (mu : ℝ)
    (hp : ContDiff ℝ 1 p) (M : ℝ) (hM : ∀ x, |deriv p x| ≤ M) (hpos : ∀ θ, 0 < p θ)
    (hbdd : BddAbove (Set.range p)) (hint : Integrable p) (hone : ∫ θ, p θ = 1)
    (hsymm : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, p, fun e => Real.exp (-(e ^ 2) / 2) / Real.sqrt (2 * Real.pi)⟩
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt,
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c ∈ Set.Icc clo chi, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Icc clo chi) ∧
        ∀ c ∈ Set.Icc clo chi, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c := by
  intro G
  obtain ⟨ςt, hςt, h⟩ := proposition_5_v2_c1_prior G hp M hM clo chi hclo hchi
  refine ⟨ςt, hςt, fun ς hς => h ς hς ?_⟩
  exact (assumption_3_gaussian_noise cmax hcmax kappa p mu ς hς.1).2
    ⟨hp.differentiable one_ne_zero, hpos, hbdd, hint, hone, hsymm, hmu⟩

