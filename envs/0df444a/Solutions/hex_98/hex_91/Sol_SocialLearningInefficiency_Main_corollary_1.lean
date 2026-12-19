-- Prove2me | solution 1 for SocialLearningInefficiency.Main.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:58:28.211485+00:00
-- url     : https://prove2.me/submissions/a4911323-83ff-45c7-a014-0cdc20d90f8b

import Theorems.hex_52.hex_ee.Thm_SocialLearningInefficiency_Main_theorem_1
import Definitions.hex_80.hex_56.Def_SocialLearningInefficiency_Main_EfficientLearning
import Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
import Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular

noncomputable section
open SocialLearningInefficiency.Main MeasureTheory

theorem solution {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) (halpha : 1 ≤ α) :
    ∀ (p : DisclosurePolicy m) (τ : TransferScheme), NoTransfers τ →
      ∀ r : Process m p τ, ¬ EfficientLearning r := by
  intro p τ hτ r heff
  rcases theorem_1 m α hcont hbayes hsymm htail halpha p τ r with h | h
  · exact h heff
  · have hfalse : ∀ᵐ ω ∂priorLaw m, False := by
      filter_upwards [h] with ω hω
      obtain ⟨n, -, hn⟩ := hω.2 (1 / 2) (by norm_num) 0
      simp [offeredMagnitude, hτ n] at hn
      linarith
    have huniv : priorLaw m Set.univ = 1 := by
      simp [priorLaw, measure_univ]
      exact ENNReal.inv_two_add_inv_two
    rw [ae_iff] at hfalse
    simp only [not_false_eq_true, Set.ofPred_true] at hfalse
    rw [huniv] at hfalse
    exact one_ne_zero hfalse
