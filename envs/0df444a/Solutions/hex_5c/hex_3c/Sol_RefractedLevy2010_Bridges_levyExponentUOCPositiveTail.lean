-- Prove2me | solution 1 for RefractedLevy2010.Bridges.levyExponentUOCPositiveTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:26:29.856805+00:00
-- url     : https://prove2.me/submissions/513d8d79-59b5-495e-8392-2c080dee88b5

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_c9.hex_ac.Thm_RefractedLevy2010_Bridges_inverseRootUOC
import Theorems.hex_6e.hex_aa.Thm_RefractedLevy2010_Bridges_positiveInverseConvergence

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (hXn : ∀ n, ¬ ((Xn n).BoundedVariation ∧ (Xn n).drift ≤ 0))
    (hUOC : UniformOnCompacts P (fun n => (Xn n).X) X.X) :
    (∀ q : ℝ, 0 < q →
      Tendsto (fun n => Phi (Xn n).ψ q) atTop (𝓝 (Phi X.ψ q))) ∧
    ∀ θ : ℝ, 0 ≤ θ → 0 < X.ψ θ →
      Tendsto (fun n => (Xn n).ψ θ) atTop (𝓝 (X.ψ θ)) := by
  classical
  have hD (𝓖 : Filtration ℝ≥0 mΩ) (Y : SpectrallyNegativeLevy P 𝓖)
      (hY : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0)) (q : ℝ) (hq : 0 ≤ q) :
      IsScaleTransformDomainBridge Y.ψ q := by
    let δ := if Y.BoundedVariation then Y.drift / 2 else 1
    have hδ : Standing Y δ := by
      by_cases hB : Y.BoundedVariation
      · have hd : 0 < Y.drift := lt_of_not_ge (fun h => hY ⟨hB,h⟩)
        simp [Standing,δ,hB,half_pos hd,half_lt_self hd]
      · simp [Standing,δ,hB]
    exact (Bridges.scalePairRootDomains Y δ q hδ hq).1
  have hr (q : ℝ) (hq : 0 < q) :
      Tendsto (fun n => Phi (Xn n).ψ q) atTop (𝓝 (Phi X.ψ q)) :=
    Bridges.inverseRootUOC X 𝓕n Xn hX hXn hUOC q hq (Phi X.ψ q)
      ⟨(hD 𝓕 X hX q hq.le).1.2.1,(hD 𝓕 X hX q hq.le).1.2.2⟩
      (fun n => Phi (Xn n).ψ q)
      (fun n => ⟨(hD (𝓕n n) (Xn n) (hXn n) q hq.le).1.2.1,
        (hD (𝓕n n) (Xn n) (hXn n) q hq.le).1.2.2⟩)
  refine ⟨hr,?_⟩
  exact Bridges.positiveInverseConvergence X.ψ (fun n => (Xn n).ψ)
    (Phi X.ψ) (fun n => Phi (Xn n).ψ)
    (fun q hq => (hD 𝓕 X hX q hq.le).1.2.1)
    (fun q θ hq hθ => ((hD 𝓕 X hX q hq.le).2 θ hθ).symm)
    (fun n q θ hq hθ => ((hD (𝓕n n) (Xn n) (hXn n) q hq.le).2 θ hθ).symm) hr
