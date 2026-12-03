-- Prove2me | solution 1 for MonteCarloBound.LowerBound.theorem1_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:20:25.588327+00:00
-- url     : https://prove2.me/submissions/478b89a5-d3e9-44dc-8f35-327213769833

import Mathlib
import Definitions.hex_8c.hex_f5.Def_SolutionQuality_SRP_Setting
import Definitions.hex_e3.hex_6c.Def_MonteCarloBound_LowerBound_Setting

open MeasureTheory ProbabilityTheory SolutionQuality.SRP MonteCarloBound.LowerBound

theorem solution {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (f : E d → Ξ → ℝ) (X : Set (E d))
    (hint : ∀ x ∈ X, Integrable (f x) μ)
    (hopt : ∃ xs ∈ X, ∀ y ∈ X, expectedCost μ f xs ≤ expectedCost μ f y)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → Ξ) (hξ : IsIIDSample P μ ξ)
    (n : ℕ) (hn : 1 ≤ n)
    (hbdd : ∀ᵐ ω ∂P,
      BddBelow ((fun x => sampleMean f (fun i => ξ i ω) n x) '' X))
    (hzint : Integrable (fun ω => saaValue f X (fun i => ξ i ω) n) P) :
    ∫ ω, saaValue f X (fun i => ξ i ω) n ∂P ≤ optValue μ f X := by
  classical
  rcases hopt with ⟨xs, hxs, hmin⟩
  rcases hξ with ⟨hξmeas, _hξind, hξlaw⟩
  have hmp (i : ℕ) : MeasurePreserving (ξ i) P μ :=
    ⟨hξmeas i, hξlaw i⟩
  have hfi (i : ℕ) : Integrable (fun ω => f xs (ξ i ω)) P :=
    (hmp i).integrable_comp_of_integrable (hint xs hxs)
  have hmeanint :
      Integrable (fun ω => sampleMean f (fun i => ξ i ω) n xs) P := by
    exact (integrable_finsetSum (Finset.range n) (fun i _ => hfi i)).const_mul
      (1 / (n : ℝ))
  have hexpect (i : ℕ) :
      ∫ ω, f xs (ξ i ω) ∂P = expectedCost μ f xs := by
    have hfm : AEStronglyMeasurable (f xs) (P.map (ξ i)) := by
      rw [hξlaw i]
      exact (hint xs hxs).aestronglyMeasurable
    simpa only [expectedCost, hξlaw i] using
      (integral_map (hξmeas i).aemeasurable hfm).symm
  have hmean :
      ∫ ω, sampleMean f (fun i => ξ i ω) n xs ∂P = expectedCost μ f xs := by
    simp only [sampleMean]
    rw [integral_const_mul,
      integral_finsetSum (Finset.range n) (fun i _ => hfi i)]
    simp only [hexpect, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hn0]
    <;> ring
  have hpointwise :
      (fun ω => saaValue f X (fun i => ξ i ω) n) ≤ᵐ[P]
        (fun ω => sampleMean f (fun i => ξ i ω) n xs) := by
    filter_upwards [hbdd] with ω hω
    exact csInf_le hω ⟨xs, hxs, rfl⟩
  have hleast : IsLeast (expectedCost μ f '' X) (expectedCost μ f xs) := by
    refine ⟨⟨xs, hxs, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hmin x hx
  calc
    ∫ ω, saaValue f X (fun i => ξ i ω) n ∂P ≤
        ∫ ω, sampleMean f (fun i => ξ i ω) n xs ∂P :=
      integral_mono_ae hzint hmeanint hpointwise
    _ = expectedCost μ f xs := hmean
    _ = optValue μ f X := hleast.csInf_eq.symm
