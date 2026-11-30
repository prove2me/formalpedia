-- Prove2me | solution 1 for FoundationsRL.E2DStructured.contextual_e2d_regret_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:23:32.553374+00:00
-- url     : https://prove2.me/submissions/053c5c44-28d2-40a6-a0fa-e64c111037a4

import Mathlib
import Definitions.hex_d1.hex_c9.Def_FoundationsRL_E2DStructured_IsRewardClass
import Definitions.hex_73.hex_5d.Def_FoundationsRL_E2DStructured_HasFiniteGame
import Definitions.hex_b8.hex_e7.Def_FoundationsRL_E2DStructured_decHull
import Definitions.hex_a7.hex_07.Def_FoundationsRL_E2DStructured_decSup
import Definitions.hex_0b.hex_f3.Def_FoundationsRL_E2DStructured_IsE2DChoice
import Definitions.hex_59.hex_5b.Def_FoundationsRL_E2DStructured_expectedGap
import Definitions.hex_47.hex_6f.Def_FoundationsRL_E2DStructured_sectionClass
import Definitions.hex_f3.hex_21.Def_FoundationsRL_E2DStructured_ContextualOnlineRegressionGuarantee
import Theorems.hex_83.hex_6e.Thm_FoundationsRL_E2DStructured_ereal_sum_bound
import Theorems.hex_38.hex_af.Thm_FoundationsRL_E2DStructured_dec_hull_eq_dec_sup

open MeasureTheory
open scoped ENNReal
open FoundationsRL.E2DStructured

theorem solution {X D Ω : Type*} [MeasurableSpace D] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Set (X → D → ℝ))
    (hF : ∀ x, IsRewardClass (sectionClass F x))
    (fstar : X → D → ℝ) (hfstar : fstar ∈ F) (γ : ℝ) (hγ : 0 < γ) (T : ℕ) (δ est : ℝ)
    (x : ℕ → Ω → X) (p : ℕ → Ω → ProbabilityMeasure D) (fhat : ℕ → Ω → X → D → ℝ)
    (hfhat : ∀ t < T, ∀ ω, Measurable (fhat t ω (x t ω)))
    (hE2D : ∀ t < T, ∀ ω, IsE2DChoice γ (sectionClass F (x t ω)) (fhat t ω (x t ω)) (p t ω))
    (horacle : ContextualOnlineRegressionGuarantee P T δ est x p fhat fstar) :
    ENNReal.ofReal (1 - δ) ≤ P {ω |
        ((∑ t ∈ Finset.range T, expectedGap (fstar (x t ω)) (p t ω) : ℝ≥0∞) : EReal) ≤
          (⨆ c : X, decSup γ (sectionClass F c)) * (T : EReal) + (γ : EReal) * (est : EReal)} ∧
    ((∀ c, HasFiniteGame (sectionClass F c)) → ENNReal.ofReal (1 - δ) ≤ P {ω |
        ((∑ t ∈ Finset.range T, expectedGap (fstar (x t ω)) (p t ω) : ℝ≥0∞) : EReal) ≤
          (⨆ c : X, decHull γ (sectionClass F c)) * (T : EReal) + (γ : EReal) * (est : EReal)}) := by
  have hmemc : ∀ c, fstar c ∈ sectionClass F c := fun c => ⟨fstar, hfstar, rfl⟩
  have ha : ENNReal.ofReal (1 - δ) ≤ P {ω |
        ((∑ t ∈ Finset.range T, expectedGap (fstar (x t ω)) (p t ω) : ℝ≥0∞) : EReal) ≤
          (⨆ c : X, decSup γ (sectionClass F c)) * (T : EReal) + (γ : EReal) * (est : EReal)} := by
    refine le_trans horacle (measure_mono ?_)
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have key := ereal_sum_bound T γ hγ.le (fun t => expectedGap (fstar (x t ω)) (p t ω))
      (fun t => sqError (p t ω) (fhat t ω (x t ω)) (fstar (x t ω)))
      (fun _ => ⨆ c : X, decSup γ (sectionClass F c)) est ?_ hω
    · rw [Finset.sum_const, Finset.card_range, EReal.nsmul_eq_mul, mul_comm] at key
      exact key
    · intro t ht
      have hsym : sqError (p t ω) (fhat t ω (x t ω)) (fstar (x t ω)) =
          sqError (p t ω) (fstar (x t ω)) (fhat t ω (x t ω)) := by
        unfold sqError
        congr 1
        funext y
        rw [sub_sq_comm]
      have h1 : decObjective γ (fstar (x t ω)) (fhat t ω (x t ω)) (p t ω) ≤
          decGame γ (sectionClass F (x t ω)) (fhat t ω (x t ω)) (p t ω) :=
        le_iSup₂ (f := fun f (_ : f ∈ sectionClass F (x t ω)) =>
          decObjective γ f (fhat t ω (x t ω)) (p t ω)) (fstar (x t ω)) (hmemc _)
      have h2 : dec γ (sectionClass F (x t ω)) (fhat t ω (x t ω)) ≤
          decSup γ (sectionClass F (x t ω)) :=
        le_iSup₂ (f := fun (g : D → ℝ) (_ : Measurable g) => dec γ (sectionClass F (x t ω)) g)
          (fhat t ω (x t ω)) (hfhat t ht ω)
      have h4 : decSup γ (sectionClass F (x t ω)) ≤ ⨆ c : X, decSup γ (sectionClass F c) :=
        le_iSup (fun c => decSup γ (sectionClass F c)) (x t ω)
      have h3 := hE2D t ht ω
      unfold IsE2DChoice at h3
      unfold decObjective at h1
      rw [hsym]
      exact h1.trans (h3.trans (h2.trans h4))
  refine ⟨ha, fun hfin => ?_⟩
  have : (⨆ c : X, decSup γ (sectionClass F c)) = ⨆ c : X, decHull γ (sectionClass F c) :=
    iSup_congr fun c => dec_hull_eq_dec_sup _ (hF c) ⟨_, hmemc c⟩ (hfin c) γ hγ
  rw [← this]
  exact ha
