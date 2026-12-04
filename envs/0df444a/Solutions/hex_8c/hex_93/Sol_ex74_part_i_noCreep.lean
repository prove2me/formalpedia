-- Prove2me | solution 1 for ex74_part_i_noCreep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:30:31.14105+00:00
-- url     : https://prove2.me/submissions/27a31fc7-7d69-49b2-a2cd-6625b4fdd19b

import Theorems.hex_a3.hex_9a.Thm_realLevyTripletAndLeftVersionPreservedByCompletionV1
import Theorems.hex_c3.hex_08.Thm_stableWeakPositivityAndMarginalsUnderReflectionV1
import Theorems.hex_8f.hex_64.Thm_rogozinStableSignedRegularityAndNegativeScalingV1
import Theorems.hex_6a.hex_39.Thm_rogozinConstantPositivityPrecludesCompoundPoissonV1
import Theorems.hex_41.hex_c0.Thm_simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
import Theorems.hex_e8.hex_63.Thm_completedNaturalFiltrationNullCompleteAndActualCoordinatesAdaptedV1
import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_76.hex_10.Thm_actualStableNormalizedDualHeightPowersV1
import Theorems.hex_9f.hex_14.Thm_actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
import Theorems.hex_ec.hex_05.Thm_nonzeroJumpKilledLaplacePowerIsSublinearV1
import Theorems.hex_bf.hex_0d.Thm_sublinearActualLadderPowerExcludesUpwardCreepingV1
import Theorems.hex_94.hex_42.Thm_positiveLevyJumpsForcePositiveLadderJumpTailV1
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch07 Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup : NNReal → Omega → NNReal)
    (Pi U : Measure Real)
    (b : Real) (sigma2 : NNReal)
    (alpha rho : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hAlpha : 0 < alpha ∧ alpha < 2)
    (hRho : 0 < rho ∧ rho < 1)
    (hNoSubordinator : (¬ ∀ᵐ omega ∂P,
          Monotone (fun t : NNReal => X t omega)) ∧
      (¬ ∀ᵐ omega ∂P,
          Monotone (fun t : NNReal => -X t omega)))
    (hPositiveJumps : 0 < Pi (Set.Ioi 0))
    (hStableScaling : ∀ t : NNReal, 0 < t ->
       ∀ B : Set Real, MeasurableSet B ->
         P {omega | X t omega ∈ B} =
           P {omega | ((t : Real) ^ (1 / alpha)) * X 1 omega ∈ B})
    (hPositivity : ∀ t : NNReal, 0 < t ->
       P {omega | 0 ≤ X t omega} = ENNReal.ofReal rho)
    (hLocalUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hAscendingPotential : ∀ B : Set Real, MeasurableSet B ->
       U B = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Lup (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega ∈ B}
         ∂volume) :
    (∀ x : Real, 0 < x ->
        Kyprianou.Ch05.creepingProbability
           P X (fun _ => (⊤ : WithTop NNReal)) x = 0) := by
  classical
  let Ωc := NullMeasurableSpace Omega P
  let Q := P.completion
  letI : IsProbabilityMeasure Q := ⟨measure_univ (μ := P)⟩
  let Xc : NNReal → Ωc → ℝ := fun t w => X t w
  let Xlc : NNReal → Ωc → ℝ := fun t w => Xleft t w
  obtain ⟨hXc,hPc,_⟩ :=
    realLevyTripletAndLeftVersionPreservedByCompletionV1 P X Xleft b sigma2 Pi hX hTriplet hLeft
  have hStablec : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      Q {w | Xc t w ∈ B} = Q {w | ((t:ℝ)^(1/alpha))*Xc 1 w ∈ B} := hStableScaling
  have hPosc : ∀ t : NNReal, 0 < t → Q {w | 0 ≤ Xc t w} = ENNReal.ofReal rho := hPositivity
  have hNC := rogozinConstantPositivityPrecludesCompoundPoissonV1 Q Xc rho hRho hPosc
  obtain ⟨hStrict,_,_⟩ :=
    stableWeakPositivityAndMarginalsUnderReflectionV1 Q Xc alpha rho hXc hRho hStablec hPosc
  have hc : 0 < ENNReal.ofReal rho := ENNReal.ofReal_pos.mpr hRho.1
  have hBound (t : NNReal) (ht : 0 < t) :
      ENNReal.ofReal rho ≤ Q {w | 0 < Xc t w} := (hStrict t ht).ge
  obtain ⟨hU,hD,_,_,_⟩ :=
    rogozinStableSignedRegularityAndNegativeScalingV1 Q Xc alpha rho hXc hRho hStablec hPosc
      (ENNReal.ofReal rho) hc hBound
  obtain ⟨G,L,D,hNat,hL,hDlocal⟩ :=
    simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1 Q Xc hXc hU hD
  obtain ⟨hComplete,hAdapted⟩ :=
    completedNaturalFiltrationNullCompleteAndActualCoordinatesAdaptedV1 Q Xc hXc G hNat
  have hInd := completedNaturalFiltrationFutureRectanglesV1 Q G Xc hXc hNat
  let ψ (θ : ℝ) : ℂ := -(Complex.I * ((b*θ:ℝ):ℂ) - (((sigma2:ℝ)*θ^2/2:ℝ):ℂ) +
    ∫ a, (Complex.exp (Complex.I*((θ*a:ℝ):ℂ)) - 1 -
      (if |a| < 1 then Complex.I*((θ*a:ℝ):ℂ) else 0)) ∂Pi)
  have hψ (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I*((θ*Xc t w:ℝ):ℂ)) ∂Q) =
      Complex.exp (-((t:ℝ):ℂ)*ψ θ) := by
    simpa only [ψ,neg_mul_neg] using hPc.2.2.2 t θ
  obtain ⟨D',ku,kd,Cu,Cd,hD',⟨hku,hCu,hPow⟩,⟨hkd,hCd,hPowD⟩,hNorm⟩ :=
    actualStableNormalizedDualHeightPowersV1 Q (fun t => G t) Xc L D hXc hNC hL hDlocal hD
      ψ hψ alpha rho hAlpha.1 hRho hStablec hPosc (ENNReal.ofReal rho) hc hBound
  have hNorm' (θ : ℝ) : ku 0 (-Complex.I*(θ:ℂ)) * kd 0 (Complex.I*(θ:ℂ)) = ψ θ := by
    simpa only [neg_mul] using hNorm θ
  obtain ⟨η,drift,H,W,φ,hφ,hRay,_,hBand,hV⟩ :=
    actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1 Q (fun t => G t)
      Xc L D' b sigma2 Pi hXc hNC hPc hL hD' hComplete hAdapted hInd
      ψ ku kd hψ hku hkd hNorm'
  have hJump := positiveLevyJumpsForcePositiveLadderJumpTailV1 Pi H W hPositiveJumps hBand hV
  have hPowφ (q : ℝ) (hq : 0 < q) : φ q = Cu*q^(alpha*rho) := by
    simpa [hRay q hq.le] using hPow q hq
  have hp := nonzeroJumpKilledLaplacePowerIsSublinearV1 η drift Cu (alpha*rho) H φ hφ hCu hJump hPowφ
  have hKU' (a z : ℂ) (ha : 0 ≤ a.re) (hz : 0 ≤ z.re) (r : NNReal) :
      (∫ w, let τ := inverseLocalTime L r w
        if τ = ⊤ then (0:ℂ)
        else Complex.exp (-a * (↑((τ.untopD 0 : NNReal) : ℝ) : ℂ) -
          z * (↑(runningMaximum Xc (τ.untopD 0) w) : ℂ)) ∂Q) =
      Complex.exp (-((r : ℝ):ℂ) * ku a z) := by
    simpa only [neg_add_rev,neg_mul,sub_eq_add_neg,add_comm] using hku a z ha hz r
  have hz := sublinearActualLadderPowerExcludesUpwardCreepingV1 Q Xc (fun t => G t)
    L ku hXc hNC hL hKU' Cu (alpha*rho) hp hPow
  intro x hx
  exact hz x hx
