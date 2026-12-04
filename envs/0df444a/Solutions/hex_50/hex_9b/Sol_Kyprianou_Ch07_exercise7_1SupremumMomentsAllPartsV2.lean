-- Prove2me | solution 1 for Kyprianou.Ch07.exercise7_1SupremumMomentsAllPartsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T05:52:56.677371+00:00
-- url     : https://prove2.me/submissions/6e1faac8-340e-4f65-9f77-b2789737a2c0

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_25.hex_af.Thm_cappedLevyProcessOneTimeMomentsV1
import Theorems.hex_07.hex_37.Thm_levyBoundedUltimateSupremumPowerFromPositiveLevyJumpsV1
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_9e.hex_91.Thm_cappedNegativeLevyJumpsGiveBoundedUpwardJumpsOfReflectionV1
import Theorems.hex_8f.hex_7a.Thm_admissibleLocalTimeWithChronologicallyBoundedJumpsGivesEverySurvivingHeightPowerV1
import Theorems.hex_bf.hex_92.Thm_exercise71PartIIWithMeasurableClockFromExactPositiveJumpMomentV1
open MeasureTheory Set Filter ProbabilityTheory Classical Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (XK : Real → NNReal → Omega → Real)
    (e : Real → Omega → NNReal)
    (Pi : Measure Real) (b : Real) (sigma2 : NNReal)
    (PiK : Real → Measure Real) (bK : Real → Real)
    (FK : Real → NNReal → MeasurableSpace Omega)
    (Ldown : Real → NNReal → Omega → NNReal)
    (n : Nat) (hn : 1 ≤ n)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hMoment : (∫⁻ x : Real in Set.Ioi 1,
       ENNReal.ofReal (x ^ n) ∂Pi) < ⊤)
    (hPiK : ∀ K : Real, 0 < K → ∀ B : Set Real, MeasurableSet B →
       PiK K B =
          Pi (B ∩ Set.Ioi (-K)) +
          (if -K ∈ B then Pi (Set.Iic (-K)) else 0))
    (hXK : ∀ K : Real, 0 < K →
       Kyprianou.Ch06.IsRealLevyProcess P (XK K) ∧
       Kyprianou.Ch06.IsLevyKhintchineTriplet
         P (XK K) (bK K) sigma2 (PiK K))
    (hDescLocal : ∀ K : Real, 0 < K →
       Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
         P (FK K) (fun t omega => -XK K t omega) (Ldown K))
    (hEMeas : ∀ q : Real, 0 < q → AEMeasurable (e q) P)
    (hE : ∀ q : Real, 0 < q →
       (∀ t : NNReal, P {omega | t < e q omega} =
         ENNReal.ofReal (Real.exp (-q * (t : Real)))) ∧
       (∀ (m : Nat) (times : Fin m → NNReal)
         (A : Fin m → Set Real) (B : Set NNReal),
         (∀ i, MeasurableSet (A i)) → MeasurableSet B →
         P {omega | e q omega ∈ B ∧
           (∀ i : Fin m, X (times i) omega ∈ A i)} =
         P {omega | e q omega ∈ B} *
         P {omega | ∀ i : Fin m, X (times i) omega ∈ A i})) :
    ((∀ K : Real, 0 < K →
       (∀ t : NNReal, 0 < t →
         Integrable (fun omega => (XK K t omega) ^ n) P) ∧
       (∀ t : NNReal, 0 < t → ∀ k : Nat,
         Integrable (fun omega =>
           let tau := Kyprianou.Ch06.inverseLocalTime (Ldown K) t omega
           if tau = ⊤ then (0 : Real)
           else (Kyprianou.Ch06.runningMaximum
             (fun s w => -XK K s w) (tau.untopD 0) omega) ^ k) P)) ∧
     (∀ q : Real, 0 < q →
       Integrable (fun omega =>
         (Kyprianou.Ch06.runningMaximum X (e q omega) omega) ^ n) P) ∧
     ((∀ k : Nat, 2 ≤ k →
         (∫⁻ x : Real in Set.Ioi 1,
           ENNReal.ofReal (x ^ k) ∂Pi) < ⊤) →
       (∀ᵐ omega ∂P,
          ∃ M : Real, ∀ t : NNReal, X t omega ≤ M) →
       ∀ k : Nat, 2 ≤ k →
         Integrable (fun omega =>
           (sSup {y : Real | ∃ t : NNReal, y = X t omega}) ^ (k - 1)) P)) := by
  have hTrip := hTriplet
  have hDesc := hDescLocal
  refine ⟨?_,?_,?_⟩
  · intro K hK
    constructor
    · apply cappedLevyProcessOneTimeMomentsV1 P XK Pi sigma2 PiK bK n hMoment _ hXK K hK
      intro c hc B hB
      simpa [Set.indicator] using hPiK c hc B hB
    · have hNull : PiK K (Iio (-K)) = 0 := by
        rw [hPiK K hK _ measurableSet_Iio]
        have hE : Iio (-K) ∩ Ioi (-K) = ∅ := by
          ext x
          simp only [mem_inter_iff,mem_Iio,mem_Ioi,mem_empty_iff_false,iff_false]
          exact fun h => h.1.not_ge h.2.le
        simp [hE]
      have hA := (hXK K hK).1
      have hTr := (hXK K hK).2
      have hJ := cappedNegativeLevyJumpsGiveBoundedUpwardJumpsOfReflectionV1
        P (XK K) hA (bK K) sigma2 (PiK K) hTr K hNull
      exact admissibleLocalTimeWithChronologicallyBoundedJumpsGivesEverySurvivingHeightPowerV1
        P (FK K) (fun t w => -XK K t w) (Ldown K)
        (Kyprianou.Ch07.realLevyProcessNegation P (XK K) hA) (hDesc K hK)
        (4*(max 1 K)) (by positivity) hJ
  · exact exercise71PartIIWithMeasurableClockFromExactPositiveJumpMomentV1
      P X hX b sigma2 Pi hTrip n hn hMoment e hEMeas hE
  · intro hk hb j hj
    exact levyBoundedUltimateSupremumPowerFromPositiveLevyJumpsV1
      P X b sigma2 Pi hX hTrip hb j hj (hk j hj)
