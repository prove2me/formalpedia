-- Prove2me | solution 1 for EthierKurtz.state_dependent_diffusion_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:32:34.285517+00:00
-- url     : https://prove2.me/submissions/cd1e9561-0165-430d-a11c-26e38eb3adac

import Theorems.hex_63.hex_b7.Thm_EthierKurtz_diffusion_stopped_modulus
import Theorems.hex_4b.hex_5a.Thm_EthierKurtz_diffusion_stopped_generator_limit
import Theorems.hex_71.hex_66.Thm_EthierKurtz_diffusion_limit_of_localized_generator
import Definitions.hex_7b.hex_37.Def_EthierKurtz_IsContinuousDiffusionLaw

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

open EthierKurtz
theorem solution
    {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)] {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Continuous a) (hb : Continuous b) (hapos : ∀ x, (a x).PosSemidef)
    (hwellposed : ∀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      ∃! Q : ProbabilityMeasure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x},
        IsContinuousDiffusionLaw a b ν
          (Q : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
          (fun t (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) => x.val t))
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X B : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (A : ∀ n, ℝ≥0 → Ω n → Matrix (Fin d) (Fin d) ℝ)
    (hXmeas : ∀ n t, Measurable (X n t)) (hBmeas : ∀ n t, Measurable (B n t))
    (hAmeas : ∀ n t i j, Measurable (fun w => A n t w i j))
    (hXpath : ∀ n, HasCadlagPaths (X n)) (hBpath : ∀ n, HasCadlagPaths (B n))
    (hApath : ∀ n i j, HasCadlagPaths (fun t w => A n t w i j))
    (hAsym : ∀ n t w i j, A n t w i j = A n t w j i)
    (hAinc : ∀ n w s t, s < t → (A n t w - A n s w).PosSemidef)
    (ℱ : ∀ n, Filtration ℝ≥0 (mΩ n))
    (hℱ : ∀ n t, ℱ n t = ⨆ s : {s : ℝ≥0 // s ≤ t},
      (MeasurableSpace.comap (X n s.val) inferInstance ⊔
        MeasurableSpace.comap (B n s.val) inferInstance ⊔
        ⨆ i : Fin d, ⨆ j : Fin d,
          MeasurableSpace.comap (fun w => A n s.val w i j) inferInstance))
    (hM : ∀ n i, IsSourceLocalMartingale (P n) (ℱ n)
      (fun t w => X n t w i - B n t w i))
    (hMM : ∀ n i j, IsSourceLocalMartingale (P n) (ℱ n)
      (fun t w => (X n t w i - B n t w i) * (X n t w j - B n t w j) - A n t w i j))
    (hXjump : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T →
      Tendsto (fun n => expectedStoppedMaxJump (P n) (X n) 2 T (diffusionExit (X n) r))
        atTop (𝓝 0))
    (hBjump : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T →
      Tendsto (fun n => expectedStoppedMaxJump (P n) (B n) 2 T (diffusionExit (X n) r))
        atTop (𝓝 0))
    (hAjump : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T → ∀ i j,
      Tendsto (fun n => expectedStoppedMaxJump (P n) (fun t w => A n t w i j) 1 T
        (diffusionExit (X n) r)) atTop (𝓝 0))
    (hBconv : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T → ∀ i, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {w | ENNReal.ofReal ε ≤ diffusionDiscrepancy (X n)
        (fun t w => B n t w i) (fun x => b x i) T (diffusionExit (X n) r) w}) atTop (𝓝 0))
    (hAconv : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T → ∀ i j, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {w | ENNReal.ofReal ε ≤ diffusionDiscrepancy (X n)
        (fun t w => A n t w i j) (fun x => a x i j) T (diffusionExit (X n) r) w}) atTop (𝓝 0))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hinitial : ∀ f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun n => ∫ w, f (X n 0 w) ∂P n) atTop (𝓝 (∫ x, f x ∂ν))) :
    ∃ Q : Measure
      ({x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} ×
        (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) //
          (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto x (𝓝[<] t) (𝓝 v)})),
      IsProbabilityMeasure Q ∧
      (∀ n, Measure.map (fun z => (z.2 n).val) Q =
        Measure.map (fun w t => X n t w) (P n)) ∧
      IsContinuousDiffusionLaw a b ν Q (fun t z => z.1.val t) ∧
      (∀ᵐ z ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(z.2 n).val t - z.1.val t‖ < ε) := by

  exact diffusion_limit_of_localized_generator a b ha hb hwellposed P X hXmeas hXpath
    (fun r hr T ε η hε hη => diffusion_stopped_modulus a b ha hb hapos P X B A hXmeas hBmeas
      hAmeas hXpath hBpath hApath hAsym hAinc ℱ hℱ hM hMM hXjump hBjump hAjump hBconv hAconv
      r hr T ε η hε hη)
    (fun r hr f hf hfsupp s t hst k q hq h => diffusion_stopped_generator_limit a b ha hb hapos
      P X B A hXmeas hBmeas hAmeas hXpath hBpath hApath hAsym hAinc ℱ hℱ hM hMM hXjump hBjump
      hAjump hBconv hAconv r hr f hf hfsupp s t hst k q hq h) ν hinitial
