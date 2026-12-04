-- Prove2me | solution 1 for originalLevyFiniteSeparatedRegionCountMeanV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:02:41.029919+00:00
-- url     : https://prove2.me/submissions/4e3cd5a9-1a19-4dec-9997-e9da2e28a594

import Theorems.hex_6c.hex_9d.Thm_ProbabilityTheory_integral_id_poissonMeasure
import Theorems.hex_b5.hex_16.Thm_ProbabilityTheory_integrable_id_poissonMeasure
import Theorems.hex_da.hex_2f.Thm_intrinsicJumpCountAEMeasurableAllPathsV1
import Theorems.hex_07.hex_0f.Thm_originalLevyCountProfileOnBoundedWindowV1
open MeasureTheory ProbabilityTheory Kyprianou.Ch04 LevyStochCalc.Poisson Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false
private theorem physicalPoissonCountAllMeansV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν]
    (N : PoissonRandomMeasure.{0,0,0} P ν) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (∫⁻ w, N.N w B ∂P) = referenceIntensity ν B := by
  let c := referenceIntensity ν B
  by_cases hc : c = ⊤
  · rw [show referenceIntensity ν B = ⊤ from hc]
    calc
      (∫⁻ w, N.N w B ∂P) = ∫⁻ _w : Ω, (⊤ : ENNReal) ∂P :=
        lintegral_congr_ae (N.infinite_at_infinite_intensity hB hc)
      _ = ⊤ := by simp
  · let k : NNReal := c.toNNReal
    have hm := N.poisson_law hB hc
    have hPo (r : NNReal) :
        (∫⁻ n : ℕ, (n : ENNReal) ∂ProbabilityTheory.poissonMeasure r) = (r : ENNReal) := by
      have he := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (ProbabilityTheory.integrable_id_poissonMeasure r) (Filter.Eventually.of_forall fun n : ℕ => Nat.cast_nonneg (α := ℝ) n)
      rw [ProbabilityTheory.integral_id_poissonMeasure] at he
      simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal] using he.symm
    calc
      (∫⁻ w, N.N w B ∂P) = ∫⁻ p : ENNReal, p ∂P.map (fun w => N.N w B) :=
        (lintegral_map (show Measurable (fun p : ENNReal => p) from measurable_id) (N.measurable_eval hB)).symm
      _ = ∫⁻ n : ℕ, (n : ENNReal) ∂ProbabilityTheory.poissonMeasure k := by
        rw [hm]
        change (∫⁻ p : ENNReal, p ∂(Measure.map (fun n : ℕ => (n : ENNReal))
          (ProbabilityTheory.poissonMeasure k))) = _
        exact lintegral_map (show Measurable (fun p : ENNReal => p) from measurable_id)
          (measurable_of_countable _)
      _ = (k : ENNReal) := hPo k
      _ = referenceIntensity ν B := ENNReal.coe_toNNReal hc


theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ)
    (b : ℝ) (sigma2 : NNReal) (ν : Measure ℝ) [SigmaFinite ν]
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTrip : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 ν)
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hL : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t)
      (𝓝 (Function.leftLim (fun s => X s w) t)))
    (hL0 : ∀ w, Function.leftLim (fun s => X s w) 0 = X 0 w)
    (T : NNReal) (S : Set ℝ) (hS : MeasurableSet S)
    (hSep : ∃ a : ℝ, 0 < a ∧ S ⊆ {z : ℝ | a < |z|})
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hSub : B ⊆ Ioc (0 : ℝ) (T : ℝ) ×ˢ S) :
    (∫⁻ w, pathJumpMeasure X (fun t v => Function.leftLim (fun s => X s v) t) w B ∂P) =
        referenceIntensity ν B := by
  let K (w : Ω) := pathJumpMeasure X (fun t v => Function.leftLim (fun s => X s v) t) w B
  obtain ⟨Ω',m,Q,hQ,N,hN⟩ :=
    originalLevyCountProfileOnBoundedWindowV1 (I := Unit) P X b sigma2 ν hX hTrip T
  letI : MeasurableSpace Ω' := m
  letI : IsProbabilityMeasure Q := hQ
  have hEq := hN S hS hSep (fun _ : Unit => B) (fun _ => hB) (fun _ => hSub)
  have hEval : Measurable (fun f : Unit → ENNReal => f ()) := measurable_pi_apply ()
  let L (t : NNReal) (w : Ω) := Function.leftLim (fun s => X s w) t
  have hmL0 : Measurable (L 0) := by
    have hEq : L 0 = X 0 := funext hL0
    rw [hEq]; exact hX.1 0
  have hK : AEMeasurable K P := intrinsicJumpCountAEMeasurableAllPathsV1
    P X L hX.1 hmL0 hR hL B hB
  have hKP : AEMeasurable (fun w (_ : Unit) => K w) P :=
    aemeasurable_pi_lambda _ (fun _ => hK)
  have hNP : Measurable (fun w (_ : Unit) => N.N w B) :=
    measurable_pi_lambda _ (fun _ => N.measurable_eval hB)
  calc
    _ = ∫⁻ f : Unit → ENNReal, f () ∂(P.map (fun w _ => K w)) :=
      (lintegral_map' hEval.aemeasurable hKP).symm
    _ = ∫⁻ f : Unit → ENNReal, f () ∂(Q.map (fun w _ => N.N w B)) := by rw [hEq]
    _ = ∫⁻ w, N.N w B ∂Q := lintegral_map hEval hNP
    _ = referenceIntensity ν B := physicalPoissonCountAllMeansV1 Q ν N B hB

