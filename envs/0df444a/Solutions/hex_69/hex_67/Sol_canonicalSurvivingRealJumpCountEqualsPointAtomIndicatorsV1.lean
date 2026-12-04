-- Prove2me | solution 1 for canonicalSurvivingRealJumpCountEqualsPointAtomIndicatorsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:42:22.142427+00:00
-- url     : https://prove2.me/submissions/27ecb3ee-b7db-4bf6-b2ff-0812585d4e94

import Theorems.hex_19.hex_58.Thm_positiveBivariateJumpWeightEqualsPointFamilyIntegralV1
import Theorems.hex_15.hex_a5.Thm_Kyprianou_Ch05_pointFamilyPairLIntegralV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set MeasureTheory ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Classical
set_option autoImplicit false

/-- On a canonical positive Poisson ladder path, lifetime-censored
real left-limit jumps selected by a positive height band are exactly
the selected, lifetime-censored active marked atoms. -/
theorem solution
    {Ω : Type} (K : ℕ → Ω → ℕ)
    (Z : ℕ → ℕ → Ω → ℝ × (ℝ × ℝ)) (w : Ω)
    (X Y : NNReal → ℝ) (E : WithTop NNReal)
    (At Ah : Set ℝ) (hAt : MeasurableSet At) (hAh : MeasurableSet Ah)
    (hPos : ∀ z ∈ Ah, 0 < z) (h : NNReal)
    (hInj : ∀ i j : ℕ × ℕ, i.2 < K i.1 w → j.2 < K j.1 w →
      (Z i.1 i.2 w).1 = (Z j.1 j.2 w).1 → i = j)
    (hMark : ∀ i : ℕ × ℕ, i.2 < K i.1 w → 0 < (Z i.1 i.2 w).1 →
      let s := (Z i.1 i.2 w).1.toNNReal
      (X s-Function.leftLim X s,Y s-Function.leftLim Y s) = (Z i.1 i.2 w).2)
    (hCover : ∀ s : NNReal, 0 < s → 0 < Y s-Function.leftLim Y s →
      ∃ i : ℕ × ℕ, i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 = (s:ℝ)) :
    (∑' s : NNReal, if 0 < s ∧ s ≤ h ∧ (s:WithTop NNReal) < E ∧
      X s-Function.leftLim X s ∈ At ∧ Y s-Function.leftLim Y s ∈ Ah
      then (1:ENNReal) else 0) =
    ∑' i : ℕ × ℕ, if i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 ∈ Ioc (0:ℝ) (h:ℝ) ∧
      (Z i.1 i.2 w).2 ∈ At ×ˢ Ah ∧ ((Z i.1 i.2 w).1.toNNReal:WithTop NNReal) < E
      then (1:ENNReal) else 0 := by
  classical
  let D : Set (ℝ × (ℝ × ℝ)) := Ioc (0:ℝ) (h:ℝ) ×ˢ (At ×ˢ Ah)
  let f (s : ℝ) : ENNReal := if (s.toNNReal:WithTop NNReal) < E then 1 else 0
  have hD : MeasurableSet D := measurableSet_Ioc.prod (hAt.prod hAh)
  have hf : Measurable f := by
    apply Measurable.ite _ measurable_const measurable_const
    exact (WithTop.measurable_coe.comp continuous_real_toNNReal.measurable) measurableSet_Iio
  calc
    _ = (∑' s : NNReal, if 0 < s ∧ s ≤ h ∧
          X s-Function.leftLim X s ∈ At ∧ Y s-Function.leftLim Y s ∈ Ah
          then f s else 0) := by
      apply tsum_congr
      intro s
      simp [f,← ite_and, and_assoc, and_left_comm, and_comm]
    _ = ∫⁻ z in D, f z.1 ∂(poissonRandomMeasure K Z w) :=
      positiveBivariateJumpWeightEqualsPointFamilyIntegralV1
        K Z w X Y At Ah hAt hAh hPos h f hf hInj hMark hCover
    _ = _ := by
      rw [← lintegral_indicator hD,pointFamilyPairLIntegralV1 K Z w
        (D.indicator (fun z => f z.1)) ((hf.comp measurable_fst).indicator hD)]
      apply tsum_congr
      intro i
      by_cases hi : i.2 < K i.1 w
      · rw [if_pos hi]
        by_cases hz : Z i.1 i.2 w ∈ D
        · rw [indicator_of_mem hz]
          have hsel := hz
          change (Z i.1 i.2 w).1 ∈ Ioc (0:ℝ) (h:ℝ) ∧ (Z i.1 i.2 w).2 ∈ At ×ˢ Ah at hsel
          simp only [hi,hsel.1,hsel.2,true_and,f]
        · rw [indicator_of_notMem hz]
          have hz' : ¬ ((Z i.1 i.2 w).1 ∈ Ioc (0:ℝ) (h:ℝ) ∧
              (Z i.1 i.2 w).2 ∈ At ×ˢ Ah) := hz
          by_cases h1 : (Z i.1 i.2 w).1 ∈ Ioc (0:ℝ) (h:ℝ)
          · have h2 : (Z i.1 i.2 w).2 ∉ At ×ˢ Ah := fun h2 => hz' ⟨h1,h2⟩
            simp [hi,h1,h2]
          · simp [hi,h1]
      · simp [hi]
