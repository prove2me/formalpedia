-- Prove2me | solution 1 for ReputationExit.nash_single_valued_regular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:15:10.347275+00:00
-- url     : https://prove2.me/submissions/53cc3363-af75-4f5a-b896-6fba82316660

import Theorems.hex_54.hex_c4.Thm_ReputationExit_proposition_5_v2_regular
import Theorems.hex_08.hex_e9.Thm_ReputationExit_nash_survival_eq_cutoff

set_option autoImplicit false

open MeasureTheory Set ReputationExit

theorem solution (G : RegimeGame)
    (hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∀ {C : Set ℝ} (c : C), (c : ℝ) ∈ Set.Icc clo chi →
        ∃ xs : ℝ, ∀ π ∈ G.nash ς (PMF.pure c),
          (∀ θ, G.attackMass ς π.1 θ = G.attackMass ς (RegimeGame.cutoff xs).1 θ) ∧
          G.survivalProb ς π.1 = G.survivalProb ς (RegimeGame.cutoff xs).1 := by
  obtain ⟨ςt, hςt, H⟩ := ReputationExit.proposition_5_v2_regular G hLip hdiff clo chi hclo hchi
  refine ⟨ςt, hςt, fun ς hς hA3 C c hc => ?_⟩
  obtain ⟨xstar, θstar, h1, -, -⟩ := H ς hς hA3
  exact ⟨xstar c, fun π hπ =>
    ReputationExit.nash_survival_eq_cutoff G hς.1 hA3 c (xstar c) (h1 c hc).2 π hπ⟩
