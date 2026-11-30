-- Prove2me | solution 1 for LogMeanVar.Complete.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:15:15.589539+00:00
-- url     : https://prove2.me/submissions/eefa9e50-3ae1-4d31-9db9-d904bf31bce8

import Definitions.hex_31.hex_bb.Def_LogMeanVar_Complete_Supplement_Equilibrium

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

open LogMeanVar
open LogMeanVar.Complete
open LogMeanVar.Complete.Supplement

/-- Dai, Jin, Kou, Xu, A Dynamic Mean-Variance Analysis for Log Returns,
SSRN 3437268 (version of Aug 2019), p.10, Theorem 1; proof p.O–10 (C.1).
Every equilibrium for (7) transfers to (8) at its own adapted annual target.
Formalization Note: γ is time varying and adapted, since this theorem precedes
Assumption A. Actual scalar state/log-return SDE solutions and all admissible
constant spikes are retained. Conditional moments use bounded-truncation versions;
finite conditional second moments express that the source criterion is defined.
No uniqueness or Markov property is inferred from a state SDE. The conclusion tests
target feasibility at all future times and keeps the reference target fixed. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : Model) (B W : ℝ≥0 → Ω → ℝ) (ρ : ℝ) (X R : ℝ → Ω → ℝ)
    (π : Policy) (γ : ℝ → Ω → ℝ) (Q : Responses Ω)
    (hM : M.Standing) (hNoise : CorrelatedNoise P F B W ρ)
    (hX : IsState M P F W X) (hAdapted : M.AdaptedAlong F X)
    (hγ : ∀ t ∈ Set.Ico 0 M.T,
      StronglyMeasurable[F t.toNNReal] (γ t) ∧ ∀ᵐ ω ∂P, 0 < γ t ω)
    (hEq : IsEquilibriumAlong M P F B X R π γ Q) :
    IsTargetEquilibriumAlong M P F B X R π Q (inducedTarget M P F R) := by
      obtain ⟨h0, h1, h2⟩ := hEq
      refine ⟨h0, h1, ?_, ?_⟩
      · exact Filter.Eventually.of_forall (fun ω s _ => le_refl _)
      · intro t ht v
        filter_upwards [h2 t ht v, (hγ t ht).2] with ω hω hγω
        intro ε hε
        have hε' : (0:ℝ) < ε * γ t ω / 2 := by positivity
        filter_upwards [hω _ hε', self_mem_nhdsWithin] with h hh hpos hG hMeet
        have hpos' : (0:ℝ) < h := hpos
        have key := hh hG
        have hTt : (0:ℝ) < M.T - t := by linarith [ht.2]
        have hQt : Q t h v t ω = R t ω := hG.2.1 ω
        have hm := hMeet t ⟨le_refl t, ht.2⟩
        unfold inducedTarget at hm
        rw [hQt, div_le_div_iff_of_pos_right hTt] at hm
        unfold reward at key
        rw [le_div_iff₀ hpos'] at key
        rw [le_div_iff₀ hpos']
        have hγp := hγω
        set a := meanCE P (F t.toNNReal) (R M.T) ω
        set b := meanCE P (F t.toNNReal) (Q t h v M.T) ω
        set c := varianceCE P (F t.toNNReal) (R M.T) ω
        set d := varianceCE P (F t.toNNReal) (Q t h v M.T) ω
        have hab : a ≤ b := by linarith
        have : -(ε * γ t ω / 2) * h ≤ γ t ω / 2 * (d - c) * 1 := by nlinarith
        have h3 : (γ t ω / 2) * (-ε * h) ≤ (γ t ω / 2) * (-c - -d) := by linarith
        exact le_of_mul_le_mul_left h3 (by positivity)
