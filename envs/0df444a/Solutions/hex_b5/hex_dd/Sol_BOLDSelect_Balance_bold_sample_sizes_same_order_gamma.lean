-- Prove2me | solution 1 for BOLDSelect.Balance.bold_sample_sizes_same_order_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:59:25.432633+00:00
-- url     : https://prove2.me/submissions/81d613d8-77ba-4407-8ff7-fdbaa1497ad9

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_ad.hex_d0.Thm_BOLDSelect_Balance_assumptions_gamma
import Theorems.hex_b8.hex_54.Thm_BOLDSelect_Balance_bold_sample_sizes_same_order_of_curvature

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∀ x y : Fin M,
      limsup (fun n =>
        (sampleCount (fun m => X m ω) n x : ℝ≥0∞) /
          (sampleCount (fun m => X m ω) n y : ℝ≥0∞)) atTop < ⊤ := by
  set a : Fin M → ℝ := fun x => μ x / 2 with ha
  set b : Fin M → ℝ := fun x => μ x + 1 with hb
  have hapos : ∀ x, 0 < a x := fun x => by simp only [ha]; linarith [hμpos x]
  have hH : ∀ x, a x < b x ∧ μ x ∈ Ioo (a x) (b x) := fun x => by
    have := hμpos x
    simp only [ha, hb]
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hP, hΘ, hA1, hA2, hA3, hC⟩ := assumptions_gamma Fam k hk hFam μ a b hapos hH
  have hC' : ∀ x, ∃ D2 : ℝ → ℝ → ℝ,
      (∀ θ ∈ (fun _ => Ioi (0:ℝ)) x, ∀ u, (u, θ) ∈ effDom Fam x →
        HasDerivAt (fun v => rateD Fam x v θ) (D2 u θ) u) ∧
      ∀ q ∈ (fun _ => Ioi (0:ℝ)) x, ContinuousAt (fun p : ℝ × ℝ => D2 p.1 p.2) (q, q) ∧ 0 < D2 q q := by
    intro x
    obtain ⟨D2, h1, h2⟩ := hC x
    refine ⟨D2, fun θ _ u hu => (h1 θ u hu).1, fun q hq => ⟨h2 q hq, ?_⟩⟩
    exact (h1 q q (hΘ.2.2 x x q hq q hq q left_mem_uIcc)).2
  exact bold_sample_sizes_same_order_of_curvature hM P Fam hP μ hμ a b hH (fun _ => Ioi 0) hΘ hA1 hA2 hA3 hC'
    W hW θ0 (fun x => hθ0 x) X hX


