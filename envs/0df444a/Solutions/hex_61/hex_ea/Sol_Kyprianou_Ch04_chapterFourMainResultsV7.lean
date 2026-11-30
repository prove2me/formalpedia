-- Prove2me | solution 1 for Kyprianou.Ch04.chapterFourMainResultsV7
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T12:21:53.516588+00:00
-- url     : https://prove2.me/submissions/c9033488-103a-4eb9-b841-fec8a8369238

import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Definitions.hex_2f.hex_cb.Def_Kyprianou_Ch04_StochasticIntegralUCPV2
import Mathlib
import Definitions.hex_87.hex_c6.Def_Kyprianou_Ch04_CompensationCertificationV3
import Definitions.hex_c5.hex_f5.Def_Kyprianou_Ch04_Exercise4_1CertificationV2
import Definitions.hex_0e.hex_1e.Def_Kyprianou_Ch04_Exercise4_2Certification
import Definitions.hex_df.hex_27.Def_Kyprianou_Ch04_Exercise4_3CertificationV3
import Definitions.hex_c4.hex_58.Def_Kyprianou_Ch04_Exercise4_4CertificationV3
import Definitions.hex_c2.hex_0f.Def_Kyprianou_Ch04_Exercise4_5CertificationV4
import Definitions.hex_19.hex_f4.Def_Kyprianou_Ch04_Exercise4_6Certification
import Definitions.hex_8e.hex_b0.Def_Kyprianou_Ch04_Exercise4_7Certification
import Definitions.hex_82.hex_bb.Def_Kyprianou_Ch04_Exercise4_8CertificationV2
import Definitions.hex_75.hex_63.Def_Kyprianou_Ch04_Exercise4_9CertificationV3
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Theorems.hex_2d.hex_e3.Thm_Kyprianou_Ch04_totalIdleTimeTrafficRegimesV2
import Theorems.hex_94.hex_9a.Thm_Kyprianou_Ch04_boundedVariationChangeOfVariables
import Theorems.hex_78.hex_19.Thm_Kyprianou_Ch04_generalLevyItoFormulaV3
import Theorems.hex_f2.hex_db.Thm_Kyprianou_Ch04_nonnegativePredictableJumpCompensationCommonNullV2
import Theorems.hex_bf.hex_5d.Thm_Kyprianou_Ch04_conditionalPredictableCompensationCommonNullV2
import Theorems.hex_f7.hex_1d.Thm_Kyprianou_Ch04_compensatedJumpIntegralTrueMartingaleAdaptedV3
import Theorems.hex_86.hex_36.Thm_Kyprianou_Ch04_kellaWhittTrueMartingale
import Theorems.hex_96.hex_9d.Thm_Kyprianou_Ch04_exponentialTimeReflectedInfimumTransform
import Theorems.hex_e7.hex_9d.Thm_Kyprianou_Ch04_limitingDrawdownTransformAndDrift
import Theorems.hex_46.hex_0c.Thm_Kyprianou_Ch04_stationaryWorkloadGeometricConvolutionV2
import Theorems.hex_d1.hex_0d.Thm_Kyprianou_Ch04_smallTimeDriftLimit
import Theorems.hex_3c.hex_67.Thm_Kyprianou_Ch04_downwardFirstPassageUndershootLaw
import Theorems.hex_77.hex_07.Thm_Kyprianou_Ch04_exercise_4_1_completeV2
import Theorems.hex_2a.hex_ea.Thm_Kyprianou_Ch04_exercise_4_2_complete
import Theorems.hex_74.hex_fb.Thm_Kyprianou_Ch04_exercise_4_3_complete_v3
import Theorems.hex_1d.hex_b6.Thm_Kyprianou_Ch04_exercise_4_4_complete_v3
import Theorems.hex_c3.hex_00.Thm_Kyprianou_Ch04_exercise_4_5_completeV4
import Theorems.hex_c5.hex_92.Thm_Kyprianou_Ch04_exercise_4_6_complete
import Theorems.hex_ea.hex_33.Thm_Kyprianou_Ch04_exercise_4_7_complete
import Theorems.hex_f0.hex_67.Thm_Kyprianou_Ch04_exercise_4_8_completeV2
import Theorems.hex_03.hex_3f.Thm_Kyprianou_Ch04_exercise_4_9_completeV3
open MeasureTheory Filter ProbabilityTheory LevyStochCalc.Poisson
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch04
/-- Cumulative Chapter 4 capstone with current corrected compensation and exercise certificates. -/
theorem solution :
    certificate_4_1_v2 ∧ certificate_4_2_v2 ∧ (∀ {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal -> Omega -> Real)
    (hLevy : ProbabilityTheory.IsLevyProcess X P)
    (triplet : ProbabilityTheory.LevyKhintchineTriple)
    (hTriplet : forall (t : NNReal) (xi : Real), charFun (P.map (X t)) xi =
        Complex.exp (((t : Real) : Complex) * Kyprianou.Ch01.levyTripleExponent triplet xi))
    (Xleft : NNReal -> Omega -> Real) (hLeftZero : ∀ᵐ omega ∂P, Xleft 0 omega = X 0 omega)
    (hLeft : ∀ᵐ omega : Omega ∂P, forall t : NNReal, 0 < t ->
        Tendsto (fun s : NNReal => X s omega) (nhdsWithin t (Set.Iio t)) (nhds (Xleft t omega)))
    (f : Real × Real -> Real) (hfJointC1 : ContDiffOn Real 1 f
      (Set.prod (Set.Ici (0 : Real)) Set.univ)) (hfSpaceC2 : forall s : NNReal,
      ContDiff Real 2 (fun x : Real => f ((s : Real), x))) (hfSpaceSecondContinuous : ContinuousOn
        (fun z : Real × Real => iteratedDeriv 2 (fun x : Real => f (z.1, x)) z.2)
        (Set.prod (Set.Ici (0 : Real)) Set.univ)),
    ∃ (stochasticIntegral : NNReal -> Omega -> Real), IsStochasticIntegralInProbabilityV2 P X
        (fun s omega => fderiv Real f ((s : Real), Xleft s omega) (0, 1)) stochasticIntegral ∧
      (∀ᵐ omega : Omega ∂P, forall t : NNReal, f ((t : Real), X t omega) = f (0, X 0 omega) +
        (∫ s in Set.Icc (0 : Real) (t : Real),
          fderiv Real f ((s : Real), X (Real.toNNReal s) omega) (1, 0) ∂volume) +
        stochasticIntegral t omega + ((triplet.gaussianVariance : Real) / 2) *
          (∫ s in Set.Icc (0 : Real) (t : Real), iteratedDeriv 2
              (fun x : Real => f ((s : Real), x)) (X (Real.toNNReal s) omega) ∂volume) +
        (∫ z in Set.prod (Set.Icc (0 : Real) (t : Real)) (Set.univ : Set Real),
          (f (z.1, Xleft (Real.toNNReal z.1) omega + z.2) -
           f (z.1, Xleft (Real.toNNReal z.1) omega) - z.2 * fderiv Real f
             (z.1, Xleft (Real.toNNReal z.1) omega) (0, 1)) ∂(pathJumpMeasure X Xleft omega)))) ∧
    certificate_4_4_v3 ∧ certificate_4_5_v3 ∧ (∀ {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (levyMeasure : Measure Real) [SigmaFinite levyMeasure]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} P levyMeasure)
    (hFuture : IsFutureIndependentPoissonMeasure P levyMeasure F N)
    (phi : Real -> Real -> Omega -> Real) (hPhi : IsAdmissiblePoissonKernel P F phi)
    (hCommon : ∀ᵐ omega ∂P, ∀ (x : Real) (t : NNReal), 0 < t →
      Tendsto (fun s : Real => phi s x omega) (nhdsWithin (t : Real) (Set.Iio (t : Real)))
        (nhds (phi (t : Real) x omega))) (hPast : ∀ (t : NNReal) (B : Set (Real × Real)),
      MeasurableSet B → B ⊆ Set.prod (Set.Icc (0 : Real) (t : Real)) Set.univ →
      Measurable[F t] (fun omega => N.N omega B)) (hKernelPast : ∀ t : NNReal,
      Measurable[(F t).prod inferInstance] (fun z : Omega × (Real × Real) =>
          if z.2.1 ∈ Set.Icc (0 : Real) (t : Real) then phi z.2.1 z.2.2 z.1 else 0))
    (hLocalFinite : ∀ (t : NNReal) (n : Nat) (omega : Omega),
      N.N omega (Set.Icc (0 : Real) (t : Real) ×ˢ spanningSets levyMeasure n) ≠ ⊤)
    (hFinite : forall t : NNReal, (∫⁻ omega, (∫⁻ s in Set.Icc (0 : Real) (t : Real),
          (∫⁻ x, ENNReal.ofReal (phi s x omega) ∂levyMeasure) ∂volume) ∂P) < ⊤),
    MeasureTheory.Martingale (fun (t : NNReal) omega =>
        (∫ z in Set.prod (Set.Icc (0 : Real) (t : Real)) Set.univ,
          phi z.1 z.2 omega ∂(N.N omega)) - (∫ s in Set.Icc (0 : Real) (t : Real),
          (∫ x, phi s x omega ∂levyMeasure) ∂volume)) F P ) ∧ certificate_4_7_v2 ∧
    certificate_4_8_v2 ∧ certificate_4_9_v2 ∧ certificate_4_10_v2 ∧ certificate_4_11_v2 ∧
    certificate_4_12_v2 ∧ certificate_exercise_4_1_v2 ∧ certificate_exercise_4_2 ∧
    certificate_exercise_4_3_v3 ∧ certificate_exercise_4_4_v3 ∧ certificate_exercise_4_5V4 ∧
    certificate_exercise_4_6 ∧ certificate_exercise_4_7 ∧ certificate_exercise_4_8_v2 ∧
    certificate_exercise_4_9_v3 := by
  exact ⟨Kyprianou.Ch04.totalIdleTimeTrafficRegimesV2,
    Kyprianou.Ch04.boundedVariationChangeOfVariables,
    Kyprianou.Ch04.generalLevyItoFormulaV3,
    Kyprianou.Ch04.nonnegativePredictableJumpCompensationCommonNullV2,
    Kyprianou.Ch04.conditionalPredictableCompensationCommonNullV2,
    Kyprianou.Ch04.compensatedJumpIntegralTrueMartingaleAdaptedV3,
    Kyprianou.Ch04.kellaWhittTrueMartingale,
    Kyprianou.Ch04.exponentialTimeReflectedInfimumTransform,
    Kyprianou.Ch04.limitingDrawdownTransformAndDrift,
    Kyprianou.Ch04.stationaryWorkloadGeometricConvolutionV2,
    Kyprianou.Ch04.smallTimeDriftLimit,
    Kyprianou.Ch04.downwardFirstPassageUndershootLaw,
    Kyprianou.Ch04.exercise_4_1_completeV2,
    Kyprianou.Ch04.exercise_4_2_complete,
    Kyprianou.Ch04.exercise_4_3_complete_v3,
    Kyprianou.Ch04.exercise_4_4_complete_v3,
    Kyprianou.Ch04.exercise_4_5_completeV4,
    Kyprianou.Ch04.exercise_4_6_complete,
    Kyprianou.Ch04.exercise_4_7_complete,
    Kyprianou.Ch04.exercise_4_8_completeV2,
    Kyprianou.Ch04.exercise_4_9_completeV3⟩
