-- Prove2me | solution 1 for PayPersuade.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:53:26.451425+00:00
-- url     : https://prove2.me/submissions/059094eb-f2cd-48b1-a05f-599c7f7ff134

import Definitions.hex_36.hex_fe.Def_PayPersuade_PPA_SQ
import Definitions.hex_b0.hex_a1.Def_PayPersuade_PPA_PBFI
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
namespace PayPersuade
namespace PPA
theorem theorem_2_core {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S]
    (E : Env Θ A S) (μ₀ : Belief Θ) (hexists : ∃ σ : Contract E μ₀, Optimal σ) :
    ∃ σ : Contract E μ₀, Optimal σ ∧ TransfersLastResort σ := by
  obtain ⟨σ, -, hob, hmax⟩ := hexists
  set D : (n : ℕ) → Hist Θ A S n → ℝ := fun n h => E.noInfoValue (E.priorAt μ₀ n h) with hD
  have hDm : ∀ n, Measurable (D n) := fun n =>
    (measurable_noInfoValue E).comp (E.measurable_priorAt μ₀ n)
  have hDb : ∃ B, ∀ n h, |D n h| ≤ B := ⟨supNorm E.u, fun n h => abs_noInfoValue_le E _⟩
  have hDloc : ∀ n (h h' : Hist Θ A S n) (r : Rec Θ A S),
      D (n + 1) (h.append r) = D (n + 1) (h'.append r) := by
    intro n h h' r
    simp only [hD, priorAt_append]
  have hDact : ∀ n (h : Hist Θ A S n) (μ : Belief Θ) (a b b' : A) (s : S) (ω : unitInterval),
      D (n + 1) (h.append (μ, a, b, s, ω)) = D (n + 1) (h.append (μ, a, b', s, ω)) := by
    intro n h μ a b b' s ω
    simp only [hD]
    rw [priorAt_append, priorAt_append]
    rfl
  have hic : IntIC σ (E.noInfoPenal μ₀) D :=
    intIC_of_obedient σ _ D hDm hDb hDact (penalAttain_noInfo E μ₀) hob
  obtain ⟨P, hP⟩ := exists_PB_FI E μ₀ σ
  obtain ⟨σ', hob', hval, hlr, -⟩ :=
    squeeze σ (E.noInfoPenal μ₀) D hDm hDb hDloc (penalBound_noInfo E μ₀) P hic
  refine ⟨σ', ⟨trivial, hob', fun c' _ hc' => ?_⟩, ?_⟩
  · rw [hval]; exact hmax c' trivial hc'
  · intro τ ς hτς
    filter_upwards [hlr τ ς hτς] with x hx hpos
    have := hx hpos
    rwa [hP] at this
end PPA
end PayPersuade
open MeasureTheory ProbabilityTheory PayPersuade
theorem solution {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    {S : Type*} [MeasurableSpace S] (hS : IsSubsetOfStandardBorel S)
    (E : Env Θ A S) (μ₀ : Belief Θ) (hexists : ∃ σ : Contract E μ₀, Optimal σ) :
    ∃ σ : Contract E μ₀, Optimal σ ∧ TransfersLastResort σ := by
  haveI := PayPersuade.PPA.BelB.measurableSingletonClass_of_isSubsetOfStandardBorel hS
  exact PayPersuade.PPA.theorem_2_core E μ₀ hexists
