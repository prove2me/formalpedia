-- Prove2me | solution 1 for KLP2012.lemma1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:23:05.343929+00:00
-- url     : https://prove2.me/submissions/f9323ff1-dc40-4088-b19b-eafa86a21a64

import Mathlib
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
import Theorems.hex_63.hex_13.Thm_KLP2012_Bridges_gaussianOriginDerivativeAllDiscounts
import Theorems.hex_21.hex_7b.Thm_KLP2012_Bridges_finiteOriginDerivativeAllDiscounts
import Theorems.hex_f7.hex_d9.Thm_KLP2012_Bridges_infiniteOriginDerivativeAllDiscounts
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    Tendsto W (𝓝[>] (0 : ℝ))
        (𝓝 (if X.BoundedVariation then X.drift⁻¹ else 0)) ∧
      ((0 < X.σ →
        Tendsto (fun x : ℝ => deriv W x) (𝓝[>] 0)
          (𝓝 (2 / X.σ ^ 2))) ∧
       (X.σ = 0 → X.ν (Iio (0 : ℝ)) < ⊤ →
        Tendsto (fun x : ℝ => deriv W x) (𝓝[>] 0)
          (𝓝 (((X.ν (Iio (0 : ℝ))).toReal + q) / (X.drift ^ 2)))) ∧
       (X.σ = 0 → X.ν (Iio (0 : ℝ)) = ⊤ →
        Tendsto (fun x : ℝ => deriv W x) (𝓝[>] 0) atTop)) := by

  have hh : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun h => hX.1 ⟨h.1, Or.inl h.2⟩
  have h0 := RefractedLevy2010.Bridges.scaleOriginExactWithoutStanding X hh q hq W hW
  refine ⟨?_, KLP2012.Bridges.gaussianOriginDerivativeAllDiscounts X hX q hq W hW,
    KLP2012.Bridges.finiteOriginDerivativeAllDiscounts X hX q hq W hW,
    KLP2012.Bridges.infiniteOriginDerivativeAllDiscounts X hX q hq W hW⟩
  have h := hW.2.2.1 0 (mem_Ici.mpr le_rfl)
  rw [← h0]
  exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

