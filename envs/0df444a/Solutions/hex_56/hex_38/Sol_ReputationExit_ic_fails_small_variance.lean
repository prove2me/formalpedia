-- Prove2me | solution 1 for ReputationExit.ic_fails_small_variance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:36:02.498822+00:00
-- url     : https://prove2.me/submissions/4e887ccd-4a4b-45b2-a70a-ba9277596722

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Theorems.hex_06.hex_6f.Thm_ReputationExit_survival_chebyshev
import Theorems.hex_e3.hex_43.Thm_ReputationExit_static_zero_cost
import Theorems.hex_87.hex_51.Thm_ReputationExit_ic_limit_algebra

set_option autoImplicit false

namespace ReputationExit.T6E

open MeasureTheory Set

lemma tail_lt_one (G : RegimeGame) {ς : ℝ} (hA3 : G.Assumption3 ς) :
    0 ≤ ∫ θ in Ici 1, G.p θ ∧ ∫ θ in Ici 1, G.p θ < 1 := by
  obtain ⟨-, -, -, hppos, -, -, -, -, hpi, hp1, -⟩ := hA3
  have hsplit := integral_add_compl (measurableSet_Ici (a := (1 : ℝ))) hpi
  rw [hp1, compl_Ici] at hsplit
  have hpos : 0 < ∫ θ in Iio 1, G.p θ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (fun θ => (hppos θ).le)) hpi.integrableOn]
    have : Function.support G.p = univ := by
      ext t; simp only [Function.mem_support, mem_univ, iff_true]; exact (hppos t).ne'
    rw [this, univ_inter, Real.volume_Iio]; exact ENNReal.zero_lt_top
  exact ⟨setIntegral_nonneg measurableSet_Ici (fun θ _ => (hppos θ).le), by linarith⟩

end ReputationExit.T6E

namespace ReputationExit

open MeasureTheory Set

/-- **The incentive constraint fails for small prior variance when `1/(1+c*) > μ`** (proof of
Theorem 2, p. 37): if the regime falls at every state `θ ≤ μ + η` under the profile `π` played
against the commitment, `π₀` is a Nash profile against zero cost, and
`var(θ)/η² ≤ 1`, `var(θ)/η² < κ`, then `(P(c*) - P(0)) / (1 - P(0)) < κ`. -/
theorem ic_fails_small_variance_main (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hA3 : G.Assumption3 ς) {C : Set ℝ} (h0 : (0 : ℝ) ∈ C) (π0 : AttackProfile)
    (hπ0 : π0 ∈ G.nash ς (PMF.pure ⟨0, h0⟩)) (π : AttackProfile)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) {η : ℝ} (hη : 0 < η)
    (hπ : ∀ θ, θ ≤ G.mu + η → θ < G.attackMass ς π.1 θ) {k : ℝ}
    (hε1 : G.variance / η ^ 2 ≤ 1) (hεk : G.variance / η ^ 2 < k) :
    (G.survivalProb ς π.1 - G.survivalProb ς π0.1) / (1 - G.survivalProb ς π0.1) < k := by
  have hA3' := hA3
  obtain ⟨-, -, -, hppos, -, -, -, -, hpi, hp1, -, -, hmu, -⟩ := hA3'
  have hf : G.survivalProb ς π.1 ≤ G.variance / η ^ 2 :=
    (survival_chebyshev G hpi (fun θ => (hppos θ).le) hp1 hvar hη ς π.1).2 hπ
  have hη0 : 0 < (1 - G.mu) / 2 := by linarith [hmu.2]
  have hη01 : (1 - G.mu) / 2 < 1 - G.mu := by linarith [hmu.2]
  have hf0 : G.survivalProb ς π0.1 = ∫ θ in Ici 1, G.p θ :=
    (static_zero_cost G hς hA3 h0 π0 hπ0 hvar hη0 hη01).2.2.1
  have ht := T6E.tail_lt_one G hA3
  rw [← hf0] at ht
  exact (ic_limit_algebra (f := G.survivalProb ς π.1) (f0 := G.survivalProb ς π0.1) (k := k)
    (ε := G.variance / η ^ 2)).2 ht.1 ht.2 hf hε1 hεk

end ReputationExit

open ReputationExit MeasureTheory Set in
theorem solution (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hA3 : G.Assumption3 ς) {C : Set ℝ} (h0 : (0 : ℝ) ∈ C) (π0 : AttackProfile)
    (hπ0 : π0 ∈ G.nash ς (PMF.pure ⟨0, h0⟩)) (π : AttackProfile)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) {η : ℝ} (hη : 0 < η)
    (hπ : ∀ θ, θ ≤ G.mu + η → θ < G.attackMass ς π.1 θ) {k : ℝ}
    (hε1 : G.variance / η ^ 2 ≤ 1) (hεk : G.variance / η ^ 2 < k) :
    (G.survivalProb ς π.1 - G.survivalProb ς π0.1) / (1 - G.survivalProb ς π0.1) < k :=
  ReputationExit.ic_fails_small_variance_main G hς hA3 h0 π0 hπ0 π hvar hη hπ hε1 hεk
