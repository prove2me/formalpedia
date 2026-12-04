-- Prove2me | solution 1 for Kyprianou.Ch07.actualUnkilledBoundedDualLadderTripletsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T16:30:11.475024+00:00
-- url     : https://prove2.me/submissions/5eebad70-33a6-4fee-9a2c-592f1411bbac

import Mathlib
import Theorems.hex_75.hex_31.Thm_Kyprianou_Ch07_actualRegularLaddersNormalizedBoundaryV1
import Theorems.hex_9f.hex_14.Thm_actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
import Theorems.hex_87.hex_32.Thm_Kyprianou_Ch06_WorkerC_ladderUnboundedSupremumLaw
import Theorems.hex_26.hex_a7.Thm_Kyprianou_Ch06_closedRightHalfPlaneIdentity
import Theorems.hex_3e.hex_34.Thm_Kyprianou_Ch02_subordinatorExponentComplexLaplaceAnalyticV1
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Theorems.hex_4f.hex_87.Thm_Kyprianou_Ch07_positiveAscendingDriftImpliesCreeping
import Theorems.hex_46.hex_62.Thm_Kyprianou_Ch07_creepingImpliesPositiveAscendingDrift
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
private theorem genuineLadderExponentExtendsKilledBernsteinTripletToBoundaryV1
    (κ : ℂ → ℂ) (η d : ℝ) (ν : Measure ℝ) (hd : 0 ≤ d)
    (hν : Integrable (fun x : ℝ => min (1:ℝ) |x|) (ν.restrict (Ioi 0)))
    (hκ : DiffContOnCl ℂ κ {z : ℂ | 0 < z.re})
    (hr : ∀ q : ℝ, 0 < q → κ (q:ℂ) = (η:ℂ) +
      ((d:ℂ)*(q:ℂ) + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-(q:ℂ)*(x:ℂ))) ∂ν)) :
    ∀ z : ℂ, 0 ≤ z.re → κ z = (η:ℂ) +
      ((d:ℂ)*z + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-z*(x:ℂ))) ∂ν) := by
  let B (z : ℂ) := (d:ℂ)*z + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-z*(x:ℂ))) ∂ν
  intro z hz
  have heq : κ z - (η:ℂ) = B z := by
    apply complexExponentialSemigroupParameterUniqueV1
    intro t ht
    let a : ℂ := -(t:ℂ)
    have hcos : DiffContOnCl ℂ (fun w => Complex.exp (a*(κ w - (η:ℂ)))) {w : ℂ | 0 < w.re} :=
      ⟨((differentiableOn_const a).mul (hκ.1.sub (differentiableOn_const (η:ℂ)))).cexp,
       (continuousOn_const.mul (hκ.2.sub continuousOn_const)).cexp⟩
    have hB : DiffContOnCl ℂ (fun w => Complex.exp (a*B w)) {w : ℂ | 0 < w.re} := by
      have h := (Kyprianou.Ch02.subordinatorExponentComplexLaplaceAnalyticV1 ν hν d hd t.toNNReal).1
      simpa only [a,B,Real.coe_toNNReal t ht] using h
    apply Kyprianou.Ch06.closedRightHalfPlaneIdentity _ _ hcos hB _ z hz
    intro q hq
    change Complex.exp (a*(κ (q:ℂ)-(η:ℂ))) = Complex.exp (a*B (q:ℂ))
    rw [hr q hq]
    simp only [B,add_sub_cancel_left]
  change κ z = (η:ℂ) + B z
  linear_combination heq

private theorem boundary (f : ℂ → ℂ → ℂ) (j e : ℝ) (v : Measure ℝ) (φ : ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2) {p | 0 ≤ p.1.re ∧ 0 ≤ p.2.re})
    (hD : ∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (f a) {z : ℂ | 0 < z.re})
    (hT : IsKilledLaplaceTriplet j e v φ) (hR : ∀ q : ℝ, 0 ≤ q → f 0 (q:ℂ) = (φ q:ℂ)) :
    ∀ z : ℂ, 0 ≤ z.re → f 0 z = (j:ℂ) +
      ((e:ℂ)*z + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-z*(x:ℂ))) ∂v) := by
  have hInt : Integrable (fun x : ℝ => min (1:ℝ) |x|) (v.restrict (Ioi 0)) :=
    by
      refine ⟨(show Measurable fun x : ℝ => min 1 |x| by fun_prop).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => le_min zero_le_one (abs_nonneg x))).mpr ?_⟩
      convert hT.2.2.2.1 using 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := v) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with x hx
      rw [abs_of_nonneg (le_of_lt hx)]
  have hCons : ContinuousOn (f 0) {z : ℂ | 0 ≤ z.re} :=
    hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨by simp,hz⟩)
  have hClose : closure {z : ℂ | 0 < z.re} ⊆ {z : ℂ | 0 ≤ z.re} :=
    closure_minimal (fun z hz => (show 0 < z.re from hz).le) (isClosed_le continuous_const Complex.continuous_re)
  refine genuineLadderExponentExtendsKilledBernsteinTripletToBoundaryV1 (f 0) j e v hT.2.1 hInt
    ⟨hD 0 (by simp),hCons.mono hClose⟩ ?_
  intro q hq
  rw [hR q hq.le,hT.2.2.2.2 q hq.le]
  push_cast
  have heq : (∫ x in Ioi (0:ℝ), (1-Complex.exp (-(q:ℂ)*(x:ℂ))) ∂v) =
      ((∫ x in Ioi (0:ℝ), (1-Real.exp (-q*x)) ∂v : ℝ):ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change (1:ℂ)-Complex.exp (-(q:ℂ)*(x:ℂ)) = ((1-Real.exp (-q*x):ℝ):ℂ)
    have hE : ((Real.exp (-q*x):ℝ):ℂ) = Complex.exp (-(q:ℂ)*(x:ℂ)) := by
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    rw [Complex.ofReal_sub,Complex.ofReal_one,hE]
  rw [heq]
  ring

private theorem zeroKilling
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ)
    (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hC : ∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hA : ∀ t : NNReal, Measurable[F t] (X t))
    (hI : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s+times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hUnb : P {w | BddAbove (range (fun t : NNReal => X t w))} = 0)
    (ku : ℂ → ℂ → ℂ)
    (hKU : ∀ (a z : ℂ), 0 ≤ a.re → 0 ≤ z.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
          (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          z * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*ku a z))
    (η d : ℝ) (ν : Measure ℝ) (φ : ℝ → ℝ)
    (hT : IsKilledLaplaceTriplet η d ν φ)
    (hφ : ∀ q : ℝ, 0 ≤ q → ku 0 (q:ℂ) = (φ q:ℂ)) :
    η = 0 := by
  have h := (Kyprianou.Ch06.WorkerC.ladderUnboundedSupremumLaw
    P F X L hX hL hC hA hI hUnb).1
  have he := hKU 0 0 (by simp) (by simp) 1
  have hi : (∫ w, (if inverseLocalTime L 1 w = ⊤ then (0:ℂ)
      else 1) ∂P) = 1 := by
    trans ∫ _w : Ω, (1:ℂ) ∂P
    · apply integral_congr_ae
      filter_upwards [h] with w hw
      simp [hw 1]
    · simp
  simp only [zero_mul,add_zero,neg_zero,Complex.exp_zero,NNReal.coe_one,
    Complex.ofReal_one,neg_mul,one_mul] at he
  rw [hi] at he
  have hz : ku 0 0 = (φ 0:ℂ) := by simpa using hφ 0 le_rfl
  rw [hz,← Complex.ofReal_neg,← Complex.ofReal_exp] at he
  have hr : Real.exp (-φ 0) = 1 := by exact_mod_cast he.symm
  have hzero : φ 0 = 0 := by
    have hq := Real.exp_injective (hr.trans Real.exp_zero.symm)
    linarith
  have hh := hT.2.2.2.2 0 le_rfl
  simp [hzero] at hh
  linarith

private theorem supportMoment
    (Pi ν W : Measure ℝ) (η d : ℝ) (φ : ℝ → ℝ)
    (hT : IsKilledLaplaceTriplet η d ν φ)
    (hSupport : Pi (Ioi (1:ℝ)) = 0)
    (hV : ∀ y : ℝ, 0 < y → ν (Ioi y) =
      ∫⁻ z : ℝ in Ici 0, Pi (Ioi (y+z)) ∂W) :
    ν (Ioi 1) = 0 ∧ (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal x ∂ν) < ⊤ := by
  have hν : ν (Ioi 1) = 0 := by
    rw [hV 1 zero_lt_one]
    have hzero : ∀ᵐ z ∂W.restrict (Ici 0), Pi (Ioi (1+z)) = 0 := by
      filter_upwards [ae_restrict_mem (μ := W) (measurableSet_Ici : MeasurableSet (Ici (0:ℝ)))] with z hz
      apply le_antisymm _ bot_le
      calc
        Pi (Ioi (1+z)) ≤ Pi (Ioi 1) := measure_mono (by
          intro x hx
          exact lt_of_le_of_lt (by change (1:ℝ) ≤ 1+z; linarith [show 0 ≤ z from hz]) hx)
        _ = 0 := hSupport
    rw [lintegral_congr_ae hzero,lintegral_zero]
  refine ⟨hν,?_⟩
  have ha : ∀ᵐ x ∂ν, x ∉ Ioi (1:ℝ) := by
    rw [ae_iff]
    simp only [not_not]; exact hν
  have hb : ∀ᵐ x ∂ν.restrict (Ioi 0), ENNReal.ofReal x = ENNReal.ofReal (min 1 x) := by
    filter_upwards [ae_restrict_of_ae ha] with x hx
    have hx' : x ≤ 1 := le_of_not_gt hx
    rw [min_eq_right hx']
  rw [lintegral_congr_ae hb]
  exact hT.2.2.2.1

/-- Two actual normalised ladder height triplets for a two-sided unbounded
    regular process with unit-bounded jumps, including their complex exponents. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (ψ : ℝ → ℂ)
    (b σ : ℝ) (sigma2 : NNReal) (Pi PiD : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hNC : ¬ IsCompoundPoissonProcess P X)
    (hND : ¬ IsCompoundPoissonProcess P (fun t w => -X t w))
    (hU : IsRegularFor P X 0 (Ici 0))
    (hD : IsRegularFor P (fun t w => -X t w) 0 (Ici 0))
    (hPi : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hPiD : IsLevyKhintchineTriplet P (fun t w => -X t w) σ sigma2 PiD)
    (hS : Pi (Ioi 1) = 0) (hSD : PiD (Ioi 1) = 0)
    (hUnb : P {w | BddAbove (range (fun t : NNReal => X t w))} = 0)
    (hUnbD : P {w | BddAbove (range (fun t : NNReal => -X t w))} = 0)
    (hψ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * ((θ*X t w : ℝ) : ℂ)) ∂P) =
        Complex.exp (-((t:ℝ):ℂ)*ψ θ)) :
    ∃ (d e : ℝ) (ν μ U W : Measure ℝ) (φ χ : ℝ → ℝ),
      IsKilledLaplaceTriplet 0 d ν φ ∧ IsKilledLaplaceTriplet 0 e μ χ ∧
      (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal x ∂ν) < ⊤ ∧
      (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal x ∂μ) < ⊤ ∧
      ν (Ioi 1) = 0 ∧ μ (Ioi 1) = 0 ∧
      (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 ↔ 0 < d) ∧
      (∀ θ : ℝ,
        ((d:ℂ)*(-Complex.I*(θ:ℂ)) + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-(-Complex.I*(θ:ℂ))*(x:ℂ))) ∂ν) *
        ((e:ℂ)*(Complex.I*(θ:ℂ)) + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-(Complex.I*(θ:ℂ))*(x:ℂ))) ∂μ) = ψ θ) ∧
      (∀ y : ℝ, 0 < y → 0 < U (Icc 0 y)) ∧
      (∀ y : ℝ, 0 < y → 0 < W (Icc 0 y)) ∧
      (∀ y : ℝ, 0 < y → ν (Ioi y) = ∫⁻ z : ℝ in Ici 0, Pi (Ioi (y+z)) ∂W) ∧
      (∀ y : ℝ, 0 < y → μ (Ioi y) = ∫⁻ z : ℝ in Ici 0, PiD (Ioi (y+z)) ∂U) := by
  classical
  let Y (t : NNReal) (w : Ω) := -X t w
  have hY := Kyprianou.Ch07.realLevyProcessNegation P X hX
  obtain ⟨F,L,D,ku,kd,hL,hD',hC,hA,hI,hKU,hKD,hCont,hContD,hDiff,hDiffD,hB⟩ :=
    Kyprianou.Ch07.actualRegularLaddersNormalizedBoundaryV1 P X ψ hX hNC hU hD hψ
  have hIA (s : NNReal) (n : Nat) (times : Fin n → NNReal)
      (A : Fin n → Set ℝ) (B : Set Ω) (hAm : ∀ i, MeasurableSet (A i)) (hBm : MeasurableSet[F s] B) :
      P {w | w ∈ B ∧ ∀ i, Y (s+times i) w - Y s w ∈ A i} =
      P B * P {w | ∀ i, Y (times i) w ∈ A i} := by
    let A' (i : Fin n) := (fun x : ℝ => -x) ⁻¹' A i
    have hh := hI s n times A' B (fun i => measurable_neg (hAm i)) hBm
    simpa only [Y,A',Set.mem_preimage,neg_sub,neg_sub_neg] using hh
  have hψD (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I * ((θ*Y t w : ℝ) : ℂ)) ∂P) =
        Complex.exp (-((t:ℝ):ℂ)*ψ (-θ)) := by
    simpa only [Y,mul_neg,neg_mul] using hψ t (-θ)
  have hBD (θ : ℝ) : kd 0 (-Complex.I*(θ:ℂ)) * ku 0 (Complex.I*(θ:ℂ)) = ψ (-θ) := by
    simpa only [Complex.ofReal_neg,mul_neg,neg_mul,neg_neg,mul_comm] using hB (-θ)
  obtain ⟨η,d,ν,W,φ,hT,hφ,hW,hWpos,hV⟩ :=
    actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
      P F X L D b sigma2 Pi hX hNC hPi hL hD' hC hA hI ψ ku kd hψ hKU hKD hB
  obtain ⟨ζ,e,μ,U,χ,hTD,hχ,hUlaw,hUpos,hVD⟩ :=
    actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
      P F Y D L σ sigma2 PiD hY hND hPiD hD' (by simpa only [Y,neg_neg] using hL)
      hC (fun t => (hA t).neg) hIA (fun θ => ψ (-θ)) kd ku hψD hKD
      (by simpa only [Y,neg_neg] using hKU) hBD
  have hη := zeroKilling P F X L hX hL hC hA hI hUnb ku hKU η d ν φ hT hφ
  have hζ := zeroKilling P F Y D hY hD' hC (fun t => (hA t).neg) hIA hUnbD kd hKD ζ e μ χ hTD hχ
  subst η
  subst ζ
  obtain ⟨hνs,hνm⟩ := supportMoment Pi ν W 0 d φ hT hS hV
  obtain ⟨hμs,hμm⟩ := supportMoment PiD μ U 0 e χ hTD hSD hVD
  have hBU := boundary ku 0 d ν φ hCont hDiff hT hφ
  have hBD' := boundary kd 0 e μ χ hContD hDiffD hTD hχ
  have hSlope (f : ℂ → ℂ) (j a : ℝ) (v : Measure ℝ) (g : ℝ → ℝ)
      (hTr : IsKilledLaplaceTriplet j a v g)
      (hf : ∀ q : ℝ, 0 ≤ q → f (q:ℂ) = (g q:ℂ)) :
      Tendsto (fun q : ℝ => (f (q:ℂ)).re/q) atTop (𝓝 a) := by
    apply (killedLaplaceExponentSlopeLimitV1 j a v g hTr).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with q hq
    simp [hf q hq]
  refine ⟨d,e,ν,μ,U,W,φ,χ,hT,hTD,hνm,hμm,hνs,hμs,?_,?_,hUpos,hWpos,hV,hVD⟩
  · constructor
    · intro h
      obtain ⟨d₀,hd₀,hlim⟩ := Kyprianou.Ch07.creepingImpliesPositiveAscendingDrift
        P X F L ku hX hNC hL (by simpa only [neg_add,neg_mul,sub_eq_add_neg] using hKU) 1 zero_lt_one h
      simpa only [tendsto_nhds_unique hlim (hSlope (ku 0) 0 d ν φ hT hφ)] using hd₀
    · intro h
      exact Kyprianou.Ch07.positiveAscendingDriftImpliesCreeping P X F L ku hX hNC hL
        (by simpa only [neg_add,neg_mul,sub_eq_add_neg] using hKU) 1 zero_lt_one
        ⟨d,h,hSlope (ku 0) 0 d ν φ hT hφ⟩
  · intro θ
    have hh := hB θ
    rw [hBU _ (by simp [Complex.mul_re]),hBD' _ (by simp [Complex.mul_re])] at hh
    simpa using hh
