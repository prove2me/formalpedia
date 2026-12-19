-- Prove2me | solution 1 for ReputationExit.proposition_5_v2_c1_prior
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:11:47.368204+00:00
-- url     : https://prove2.me/submissions/c5ab9a5c-cbaa-477f-8a95-3f5d1fe17452

import Theorems.hex_54.hex_c4.Thm_ReputationExit_proposition_5_v2_regular
import Theorems.hex_5b.hex_7a.Thm_ReputationExit_c1_prior_regular

set_option autoImplicit false

open MeasureTheory Set ReputationExit

theorem solution (G : RegimeGame) (hp : ContDiff ℝ 1 G.p) (M : ℝ) (hM : ∀ x, |deriv G.p x| ≤ M)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c ∈ Set.Icc clo chi, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Icc clo chi) ∧
        ∀ c ∈ Set.Icc clo chi, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c := by
  by_cases hpos : ∀ x, 0 < G.p x
  · exact ReputationExit.proposition_5_v2_regular G ⟨M, fun s t =>
      (ReputationExit.c1_prior_regular G.p hp hM (hpos 0)).1 s t⟩
      (fun θ _ => ⟨_, (ReputationExit.c1_prior_regular G.p hp hM (hpos θ)).2⟩) clo chi hclo hchi
  · exact ⟨1, one_pos, fun ς _ hA3 => absurd hA3.2.2.2.1 hpos⟩
