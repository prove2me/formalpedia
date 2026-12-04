-- Prove2me | solution 1 for actualAscendingBivariateJumpRatesAndCommonRenewalKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T01:31:50.356769+00:00
-- url     : https://prove2.me/submissions/f74cb042-b0be-48cb-ab88-f460695aef49

import Theorems.hex_8a.hex_e3.Thm_actualAdmissibleClockHasGenuineStoppedBivariateCompanionV1
import Theorems.hex_9e.hex_16.Thm_nonnegativeBivariateSubordinatorRealPairStationaryIndependentV1
import Theorems.hex_d5.hex_79.Thm_actualAndGenuineCompanionOvershootsShareRestrictedRenewalKernelV1
import Theorems.hex_1a.hex_94.Thm_originalIntrinsicPositiveHeightCountHasGenuineKilledMeanV1
import Theorems.hex_b1.hex_fe.Thm_ProbabilityTheory_IsLevyMeasure_isLevyMeasure_iff
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Mathlib.MeasureTheory.Measure.NullMeasurable
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi : Measure Real)
    (Uhat : Measure (NNReal × Real))
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hXTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F (fun t omega => -X t omega) Ldown)
    (hWienerHopfScale :
      Real.log
        (∫ omega,
          let tau := Kyprianou.Ch06.inverseLocalTime Lup 1 omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-((tau.untopD (0 : NNReal) : NNReal) : Real)) ∂P) *
      Real.log
        (∫ omega,
          let tau := Kyprianou.Ch06.inverseLocalTime Ldown 1 omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-((tau.untopD (0 : NNReal) : NNReal) : Real)) ∂P) = 1)
    (hUhat : ∀ B : Set (NNReal × Real), MeasurableSet B →
      Uhat B =
        ∫⁻ s : Real in Set.Ici 0,
          P {omega | let tau :=
            Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal s) omega
            tau ≠ ⊤ ∧
            ((tau.untopD 0),
             Kyprianou.Ch06.runningMaximum
                (fun t omega => -X t omega) (tau.untopD 0) omega) ∈ B}
          ∂volume) :

      ∃ (nuAsc : Measure (NNReal × ℝ)) (eta : ℝ),
        SigmaFinite Pi ∧ 0 ≤ eta ∧
        (∀ (At : Set NNReal), MeasurableSet At →
          ∃ U : Measure ℝ,
            (∀ x > (0:ℝ), U (Icc 0 x) ≠ 0 ∧ U (Icc 0 x) ≠ ⊤) ∧
            (∀ d > (0:ℝ), nuAsc {p | p.1 ∈ At ∧ d < p.2} < ⊤) ∧
            (∀ x y : ℝ, 0 < x → 0 < y →
              (∫⁻ g in Icc 0 x, nuAsc {p | p.1 ∈ At ∧ y+x-g < p.2} ∂U) =
                ∫⁻ g in Icc 0 x,
                  ∫⁻ p : NNReal × ℝ in {p | p.1 ∈ At ∧ 0 ≤ p.2},
                    Pi (Ioi (y+x-g+p.2)) ∂Uhat ∂U)) ∧
        (∀ (At : Set NNReal) (Ah : Set ℝ), MeasurableSet At → MeasurableSet Ah →
          (∀ z ∈ Ah, 0 < z) → ∀ h : ℝ, 0 < h →
            (∫⁻ omega,
            (∑' s : NNReal,
              if 0 < s ∧ s ≤ Real.toNNReal h then
                let tau := Kyprianou.Ch06.inverseLocalTime Lup s omega
                let tauLeft :=
                  Kyprianou.Ch06.inverseLocalTimeLeft Lup s omega
                if tau ≠ ⊤ ∧ tauLeft ≠ ⊤ ∧
                    ((tau.untopD 0 - tauLeft.untopD 0),
                     Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega -
                     sSup {a : Real | ∃ r : NNReal, r < s ∧
                       (Kyprianou.Ch06.inverseLocalTime Lup r omega) ≠ ⊤ ∧
                       a = Kyprianou.Ch06.runningMaximum X
                         ((Kyprianou.Ch06.inverseLocalTime Lup r omega).untopD 0) omega})
                      ∈ {zh | zh.1 ∈ At ∧ zh.2 ∈ Ah}
                then (1 : ENNReal) else 0
              else 0) ∂P) =
              (∫⁻ s : ℝ in Ioc 0 h,
                ENNReal.ofReal (Real.exp (-eta*s)) ∂volume) *
                nuAsc {p | p.1 ∈ At ∧ p.2 ∈ Ah}) := by
  obtain ⟨hXc,hUpc,hD,hA,Γ,mΓ,Q,Z,E,η,dT,dH,ν,hQ,hZ,hZ0,hEm,hB,hη,hEInd,hSurv,
      hJoint,hMarg,hν0,hSF,hBiv⟩ :=
    actualAdmissibleClockHasGenuineStoppedBivariateCompanionV1 P X F Lup hX hUp
  letI : MeasurableSpace Γ := mΓ
  letI : IsProbabilityMeasure Q := hQ
  letI : SigmaFinite ν := hSF
  obtain ⟨hStat,hInd⟩ := nonnegativeBivariateSubordinatorRealPairStationaryIndependentV1 Q Z hZ
  have hE0 : Q {w | (0:WithTop NNReal) < E w} = 1 := by simpa using hSurv 0
  have hPi : ProbabilityTheory.IsLevyMeasure Pi :=
    ProbabilityTheory.IsLevyMeasure.isLevyMeasure_iff.mpr ⟨hXTriplet.1,hXTriplet.2.1⟩
  let nuAsc := ν.map (fun z : ℝ × ℝ => (z.1.toNNReal,z.2))
  refine ⟨nuAsc,η,hPi.sigmaFinite,hη,?_,?_⟩
  · exact actualAndGenuineCompanionOvershootsShareRestrictedRenewalKernelV1
      P Q X F Lup Ldown b sigma2 Pi Uhat hX hNonCompound hXTriplet hUp hDown hWienerHopfScale
      hUhat Z E η dT dH ν hZ hZ0 hEm hE0 hν0 hBiv hStat hInd hXc hUpc hD hA hB hMarg hJoint
  · exact originalIntrinsicPositiveHeightCountHasGenuineKilledMeanV1
      P Q X Lup hXc Z E hZ hEm hEInd η dT dH ν hSurv hBiv hStat hInd hA hMarg
