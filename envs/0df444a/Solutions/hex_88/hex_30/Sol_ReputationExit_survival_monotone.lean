-- Prove2me | solution 1 for ReputationExit.survival_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:27:22.958814+00:00
-- url     : https://prove2.me/submissions/9b771b89-91df-49f8-86b8-9cee8a8cf3b0

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set

/-- **Survival is decreasing in the attack** (p. 21: "the game is clearly monotone when `A` is
ordered in the standard way"). (1) For a scalar aggregate attack, `f(A) = P_θ(A ≤ θ)` is strictly
decreasing in `A`. (2) If the attack profile `π'` dominates `π` pointwise, the aggregate attack
under `π'` is larger at every state and the survival probability under `π'` is smaller. -/
theorem survival_monotone_main (G : RegimeGame) (hqpos : ∀ x, 0 < G.q x)
    (hqi : Integrable G.q) (hppos : ∀ x, 0 < G.p x) (hpi : Integrable G.p) (ς : ℝ) :
    (∀ A A' : ℝ, A < A' → ∫ θ in Ici A', G.p θ < ∫ θ in Ici A, G.p θ) ∧
    ∀ π π' : AttackProfile, (∀ x, π.1 x ≤ π'.1 x) →
      (∀ θ, G.attackMass ς π.1 θ ≤ G.attackMass ς π'.1 θ) ∧
      G.survivalProb ς π'.1 ≤ G.survivalProb ς π.1 := by
  constructor
  · intro A A' hAA'
    have hsplit : ∫ θ in Ici A, G.p θ = (∫ θ in Ico A A', G.p θ) + ∫ θ in Ici A', G.p θ := by
      rw [← Ico_union_Ici_eq_Ici hAA'.le]
      exact setIntegral_union ((Iio_disjoint_Ici le_rfl).mono_left Ico_subset_Iio_self) measurableSet_Ici hpi.integrableOn
        hpi.integrableOn
    have hpos : 0 < ∫ θ in Ico A A', G.p θ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall (fun θ => (hppos θ).le)) hpi.integrableOn]
      have : Function.support G.p = univ := by
        ext t; simp only [Function.mem_support, mem_univ, iff_true]; exact (hppos t).ne'
      rw [this, univ_inter, Real.volume_Ico]
      exact ENNReal.ofReal_pos.2 (by linarith)
    linarith
  · intro π π' hle
    have hA : ∀ θ, G.attackMass ς π.1 θ ≤ G.attackMass ς π'.1 θ := by
      intro θ
      unfold RegimeGame.attackMass
      have hint : ∀ ρ : AttackProfile, Integrable (fun e => ρ.1 (θ + ς * e) * G.q e) := by
        intro ρ
        refine hqi.bdd_mul (c := 1)
          ((ρ.2.1.comp (measurable_const.add (measurable_id.const_mul ς))).aestronglyMeasurable)
          (Filter.Eventually.of_forall (fun e => ?_))
        have := ρ.2.2 (θ + ς * e)
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
      exact integral_mono (hint π) (hint π')
        (fun e => mul_le_mul_of_nonneg_right (hle _) (hqpos e).le)
    refine ⟨hA, ?_⟩
    unfold RegimeGame.survivalProb
    exact setIntegral_mono_set hpi.integrableOn
      (Filter.Eventually.of_forall (fun θ => (hppos θ).le))
      (Filter.Eventually.of_forall (fun θ hθ => le_trans (hA θ) hθ))

end ReputationExit

open ReputationExit MeasureTheory Set in
theorem solution (G : RegimeGame) (hqpos : ∀ x, 0 < G.q x)
    (hqi : Integrable G.q) (hppos : ∀ x, 0 < G.p x) (hpi : Integrable G.p) (ς : ℝ) :
    (∀ A A' : ℝ, A < A' → ∫ θ in Ici A', G.p θ < ∫ θ in Ici A, G.p θ) ∧
    ∀ π π' : AttackProfile, (∀ x, π.1 x ≤ π'.1 x) →
      (∀ θ, G.attackMass ς π.1 θ ≤ G.attackMass ς π'.1 θ) ∧
      G.survivalProb ς π'.1 ≤ G.survivalProb ς π.1 :=
  ReputationExit.survival_monotone_main G hqpos hqi hppos hpi ς
