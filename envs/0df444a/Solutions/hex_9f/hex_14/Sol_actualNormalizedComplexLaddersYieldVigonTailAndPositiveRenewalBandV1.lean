-- Prove2me | solution 1 for actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:07:35.025271+00:00
-- url     : https://prove2.me/submissions/628cfc26-3398-41ea-b28a-03611bb02101

import Theorems.hex_37.hex_f1.Thm_Kyprianou_Ch07_vigonAscendingLadderJumpTail
import Theorems.hex_a9.hex_0f.Thm_realRayLadderBernsteinTripletExistsForCompatibleClockV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_92.hex_3e.Thm_actualBivariateLadderPotentialExistsOnCompleteSampleV1
import Theorems.hex_de.hex_b9.Thm_actualLadderRenewalMassPositiveOnEveryNearZeroBandV1
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem actualHeightRayRealFromJointComplexForVigonV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (κ : ℂ → ℂ → ℂ)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
          (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*κ a b)) :
    ∀ (r : NNReal) (q : ℝ), 0 ≤ q →
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then (0:ℝ) else Real.exp (-q * runningMaximum X (t.untopD 0) w) ∂P) =
        Real.exp (-(r:ℝ)*(κ 0 (q:ℂ)).re) := by
  classical
  intro r q hq
  let f (w : Ω) : ℝ := let t := inverseLocalTime L r w
    if t = ⊤ then 0 else Real.exp (-q * runningMaximum X (t.untopD 0) w)
  have hF : (∫ w, (f w : ℂ) ∂P) = Complex.exp (-(↑(r : ℝ) : ℂ)*κ 0 (q:ℂ)) := by
    rw [← hκ 0 (q:ℂ) (by simp) (by simpa using hq) r]
    apply integral_congr_ae
    filter_upwards [] with w
    dsimp only [f]
    split_ifs
    · simp
    · rw [Complex.ofReal_exp]
      simp only [Complex.ofReal_mul,Complex.ofReal_neg,zero_mul,zero_add,neg_mul]
  rw [integral_complex_ofReal] at hF
  have hNorm := congrArg (fun z : ℂ => ‖z‖) hF
  have hf : 0 ≤ ∫ w, f w ∂P := integral_nonneg (fun w => by
    dsimp only [f]; split_ifs <;> positivity)
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hf,Complex.norm_exp,
    Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero] using hNorm

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (Lup Ldown : NNReal → Ω → NNReal)
    (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hPi : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLU : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLD : IsAdmissibleLocalTimeAtMaximum P F (fun s w => -X s w) Ldown)
    (hC : ∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hA : ∀ t : NNReal, Measurable[F t] (X t))
    (hI : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s + times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (Ψ : ℝ → ℂ) (ku kd : ℂ → ℂ → ℂ)
    (hΨ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * Ψ θ))
    (hKU : ∀ (a z : ℂ), 0 ≤ a.re → 0 ≤ z.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Lup r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
          (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          z * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*ku a z))
    (hKD : ∀ (a z : ℂ), 0 ≤ a.re → 0 ≤ z.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Ldown r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
          (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          z * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kd a z))
    (hBoundary : ∀ θ : ℝ, ku 0 (-Complex.I*(θ:ℂ)) * kd 0 (Complex.I*(θ:ℂ)) = Ψ θ) :
    ∃ (η drift : ℝ) (PiH W : Measure ℝ) (φ : ℝ → ℝ),
      Kyprianou.Ch05.IsKilledLaplaceTriplet η drift PiH φ ∧
      (∀ q : ℝ, 0 ≤ q → ku 0 (q:ℂ) = (φ q:ℂ)) ∧
      (∀ B : Set ℝ, MeasurableSet B → W B =
        ∫⁻ r : ℝ in Ici 0, P {w | let t := inverseLocalTime Ldown r.toNNReal w
          t ≠ ⊤ ∧ runningMaximum (fun s z => -X s z) (t.untopD 0) w ∈ B} ∂volume) ∧
      (∀ y : ℝ, 0 < y → 0 < W (Icc 0 y)) ∧
      ∀ y : ℝ, 0 < y → PiH (Ioi y) = ∫⁻ z : ℝ in Ici 0, Pi (Ioi (y+z)) ∂W := by
  classical
  let N := fun t w => -X t w
  have hN : IsRealLevyProcess P N := Kyprianou.Ch07.realLevyProcessNegation P X hX
  have hLm (t : NNReal) : Measurable (Ldown t) := (hLD.2.2.1 t).mono (hLD.1.2 t) le_rfl
  have hMono := hLD.2.2.2.1.mono (fun _ hw => hw.2.1)
  obtain ⟨V,hV⟩ := actualBivariateLadderPotentialExistsOnCompleteSampleV1 P N Ldown hN hLm hMono
  let W := V.map Prod.snd
  have hW (B : Set ℝ) (hB : MeasurableSet B) :
      W B = ∫⁻ r : ℝ in Ici 0, P {w | let t := inverseLocalTime Ldown r.toNNReal w
        t ≠ ⊤ ∧ runningMaximum N (t.untopD 0) w ∈ B} ∂volume := by
    rw [show W = V.map Prod.snd from rfl,Measure.map_apply measurable_snd hB,
      hV _ (measurable_snd hB)]
    rfl
  obtain ⟨η,drift,PiH,φ,hTr,hφ⟩ := realRayLadderBernsteinTripletExistsForCompatibleClockV1
    P X F Lup ku hX hLU hC hA hI (by
      intro a z ha hz r
      simpa only [neg_add,neg_mul,sub_eq_add_neg] using hKU a z ha hz r)
  have hRealU := actualHeightRayRealFromJointComplexForVigonV1 P X Lup ku hKU
  have hRealD := actualHeightRayRealFromJointComplexForVigonV1 P N Ldown kd hKD
  have hRealU' (r : NNReal) (q : ℝ) (hq : 0 ≤ q) :
      (∫ w, let t := inverseLocalTime Lup r w
        if t = ⊤ then (0:ℝ) else Real.exp (-q * runningMaximum X (t.untopD 0) w) ∂P) =
        Real.exp (-(r:ℝ)*φ q) := by
    simpa only [hφ q hq,Complex.ofReal_re] using hRealU r q hq
  have hIC (θ : ℝ) : (Complex.I*(θ:ℂ)).re = 0 := by simp [Complex.mul_re]
  have hUC (r : NNReal) (θ : ℝ) :
      (∫ w, let t := inverseLocalTime Lup r w
        if t = ⊤ then (0:ℂ) else Complex.exp
          (Complex.I * (θ:ℂ) * (↑(runningMaximum X (t.untopD 0) w) : ℂ)) ∂P) =
        Complex.exp (-(↑(r:ℝ):ℂ) * ku 0 (-(Complex.I*(θ:ℂ)))) := by
    simpa only [zero_mul,zero_add,neg_mul,neg_neg] using
      hKU 0 (-(Complex.I*(θ:ℂ))) (by simp) (by simp [hIC θ]) r
  have hDC (r : NNReal) (θ : ℝ) :
      (∫ w, let t := inverseLocalTime Ldown r w
        if t = ⊤ then (0:ℂ) else Complex.exp
          (-(Complex.I * (θ:ℂ)) * (↑(runningMaximum N (t.untopD 0) w) : ℂ)) ∂P) =
        Complex.exp (-(↑(r:ℝ):ℂ) * kd 0 (Complex.I*(θ:ℂ))) := by
    simpa only [zero_mul,zero_add,neg_mul] using hKD 0 (Complex.I*(θ:ℂ)) (by simp) (by simp [hIC θ]) r
  refine ⟨η,drift,PiH,W,φ,hTr,hφ,hW,?_,?_⟩
  · apply actualLadderRenewalMassPositiveOnEveryNearZeroBandV1 P N Ldown W (kd 0 1).re hN ?_ hW
    intro r
    simpa only [Complex.ofReal_one,neg_mul,one_mul] using hRealD r 1 zero_le_one
  · exact Kyprianou.Ch07.vigonAscendingLadderJumpTail P X F Lup Ldown
      b sigma2 Pi PiH W η drift φ Ψ (ku 0) (kd 0)
      hX hNC hPi hLU hLD hTr hRealU' hφ hRealD hΨ hUC hDC
      (fun θ => by simpa only [neg_mul] using hBoundary θ) hW
