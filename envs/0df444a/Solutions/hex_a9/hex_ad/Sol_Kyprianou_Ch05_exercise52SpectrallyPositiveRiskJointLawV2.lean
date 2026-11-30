-- Prove2me | solution 1 for Kyprianou.Ch05.exercise52SpectrallyPositiveRiskJointLawV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:50:56.327228+00:00
-- url     : https://prove2.me/submissions/296727fd-f82a-4122-82fb-4782c27a72c5

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_89.hex_25.Thm_Kyprianou_Ch05_exercise52CorrectedPassagePositivityV1
import Theorems.hex_76.hex_65.Thm_Kyprianou_Ch05_exercise52ComparisonTailLimitV1
import Theorems.hex_ca.hex_4d.Thm_Kyprianou_Ch05_exercise52IntegratedTailProbabilityV1
import Theorems.hex_1b.hex_3f.Thm_Kyprianou_Ch05_WorkerG_defectiveKernelRealSeries
import Theorems.hex_38.hex_0d.Thm_Kyprianou_Ch05_WorkerG_generalPhysicalRiskKernel

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open MeasureTheory Set Filter AvramDividend.Classical
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set Topology AvramDividend.Classical
open Kyprianou.Ch05

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y X Xleft : NNReal → Omega → Real)
    (triplet : ProbabilityTheory.LevyKhintchineTriple)
    (hLevy : ProbabilityTheory.IsLevyProcess Y P)
    (hLK : ∀ (t : NNReal) (xi : Real),
      charFun (P.map (Y t)) xi =
        Complex.exp (((t : Real) : Complex) *
          Kyprianou.Ch01.levyTripleExponent triplet xi))
    (hBV : triplet.gaussianVariance = 0 ∧
       (∫⁻ z in Set.Ioo (-1 : Real) 1,
         ENNReal.ofReal |z| ∂triplet.levyMeasure) < ⊤)
    (hPositiveJumps : triplet.levyMeasure (Set.Iio 0) = 0)
    (hDownwardDrift : ∀ᵐ omega : Omega ∂P,
      Tendsto (fun t : NNReal => Y t omega) atTop atBot)
    (m : Real)
    (hM : m =
       ∫ z in Set.Ioi (0 : Real),
         (triplet.levyMeasure (Set.Ioi z)).toReal ∂volume)
    (hMPositive : 0 < m)
    (hMFinite : IntegrableOn
      (fun z : Real => (triplet.levyMeasure (Set.Ioi z)).toReal)
      (Set.Ioi 0) volume)
    (d : Real)
    (hDrift : d = -(triplet.drift -
      ∫ z in Set.Ioo (-1 : Real) 1, z ∂triplet.levyMeasure))
    (hNetProfit : m < d)
    (F : Measure Real)
    (hJumpLaw : F = ascendingRecordJumpDistribution
      triplet.levyMeasure m)
    (deathX : Omega → WithTop NNReal)
    (hX : IsKilledSubordinator P X deathX 0)
    (hXCompoundPoisson : ∀ (t : NNReal) (theta : Real),
        0 ≤ theta →
          (∫ omega, Real.exp (-theta*X t omega) ∂P) =
            Real.exp (-(t : Real) *
              (∫ z in Set.Ioi 0,
                (1-Real.exp (-theta*z)) ∂F)))
    (hLeftX : IsLeftLimitVersion P X Xleft)

    :
    let r := m / d
    let convPow : Nat → Measure Real :=
      Nat.rec (Measure.dirac (0 : Real)) (fun _ mu => mu.conv F)
    let kernel : Real → Set Real → Set Real → Real :=
      fun x A B => r * ∑' n : Nat, r ^ n *
        (∫⁻ z in Set.Icc (0 : Real) x,
          ∫⁻ j in Set.Ioi (x-z),
            (Set.indicator {j : Real | z+j-x ∈ A ∧ x-z ∈ B}
              (fun _ : Real => (1 : ENNReal)) j)
              ∂F ∂(convPow n)).toReal
    (∀ x : Real, 0 < x →
      0 < (P {omega : Omega |
        PassageFinite Y (fun _ => (⊤ : WithTop NNReal)) x omega}).toReal ∧
      (P {omega : Omega | PassageFinite X deathX x omega}).toReal = 1 ∧
      (P {omega : Omega |
        PassageFinite Y (fun _ => (⊤ : WithTop NNReal)) x omega}).toReal =
          kernel x Set.univ Set.univ ∧
      (∀ A B : Set Real, MeasurableSet A → MeasurableSet B →
        (P {omega : Omega |
           PassageFinite Y (fun _ => (⊤ : WithTop NNReal)) x omega ∧
           passageOvershoot Y (fun _ => (⊤ : WithTop NNReal)) x omega ∈ A ∧
           x - runningSupremumBefore Y
             (passageFiniteTime Y
               (fun _ => (⊤ : WithTop NNReal)) x omega) omega ∈ B}).toReal =
          kernel x A B ∧
        conditionalRunningSupremumPair P Y
          (fun _ => (⊤ : WithTop NNReal)) x A B =
          kernel x A B / kernel x Set.univ Set.univ)) ∧
    ((IntegrableOn
       (fun z : Real => z * (triplet.levyMeasure (Set.Ioi z)).toReal)
       (Set.Ioi 0) volume) →
    ∀ u y : Real, 0 < u → 0 < y →
      Tendsto
        (fun x : Real =>
          (P {omega : Omega |
          PassageFinite X deathX x omega ∧
          passageOvershoot X deathX x omega ∈ Set.Ioi u ∧
          passageUndershoot X Xleft deathX x omega ∈ Set.Ioi y}).toReal)
        atTop
        (nhds
          ((∫ z in Set.Ioi (u+y),
              (F (Set.Ioi z)).toReal ∂volume) /
                (∫ z : Real, z ∂F))))
 := by
  classical
  dsimp only
  let r := m/d
  let K (x : ℝ) (A B : Set ℝ) : ℝ :=
    r * ∑' n : Nat, r^n *
      (renewalJointKernel (renewalConvolutionPower F n) F x A B).toReal
  have hd : 0 < d := hMPositive.trans hNetProfit
  have hr : 0 ≤ r := div_nonneg hMPositive.le hd.le
  have hr1 : r < 1 := (div_lt_one hd).2 hNetProfit
  let : IsProbabilityMeasure F := hJumpLaw ▸
    Kyprianou.Ch05.exercise52IntegratedTailProbabilityV1 triplet.levyMeasure m hMPositive hM
  have hcell (x : ℝ) (A B : Set ℝ) (n : ℕ) :
      renewalJointKernel (renewalConvolutionPower F n) F x A B =
      ∫⁻ z in Icc (0 : ℝ) x,
        ∫⁻ j in Ioi (x-z),
          (Set.indicator {j : ℝ | z+j-x ∈ A ∧ x-z ∈ B}
            (fun _ : ℝ => (1 : ENNReal)) j) ∂F ∂(Nat.rec (Measure.dirac (0 : ℝ)) (fun _ mu => mu.conv F) n) := by
    unfold renewalJointKernel
    change (∫⁻ z in Icc (0 : ℝ) x, _ ∂(renewalConvolutionPower F n)) = _
    have hn : renewalConvolutionPower F n =
        Nat.rec (Measure.dirac (0 : ℝ)) (fun _ mu => mu.conv F) n := by rfl
    rw [← hn]
    apply lintegral_congr
    intro z
    apply lintegral_congr
    intro j
    rw [Set.indicator_apply]
    have he : j-(x-z) = z+j-x := by ring
    simp [he]
  have hJoint (x : ℝ) (hx : 0 < x) (A B : Set ℝ)
      (hA : MeasurableSet A) (hB : MeasurableSet B) :
      (P {w | PassageFinite Y (fun _ => ⊤) x w ∧
        passageOvershoot Y (fun _ => ⊤) x w ∈ A ∧
        x - runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w ∈ B}).toReal =
      K x A B := by
    have h := Kyprianou.Ch05.WorkerG.generalPhysicalRiskKernel P Y hLevy triplet hLK hBV hPositiveJumps
      m hMPositive hM d hDrift hNetProfit x hx A B hA hB
    dsimp only at h
    rw [← hJumpLaw] at h
    rw [h]
    exact Kyprianou.Ch05.WorkerG.defectiveKernelRealSeries r hr hr1 F x A B
  have hPass (x : ℝ) (hx : 0 < x) :
      (P {w | PassageFinite Y (fun _ => ⊤) x w}).toReal = K x univ univ := by
    simpa using hJoint x hx univ univ MeasurableSet.univ MeasurableSet.univ
  have hP := exercise52CorrectedPassagePositivityV1 P Y X Xleft triplet hLevy hLK hBV
    hPositiveJumps hDownwardDrift m hM hMPositive F hJumpLaw deathX hX hXCompoundPoisson hLeftX
  refine ⟨?_,exercise52ComparisonTailLimitV1 P Y X Xleft triplet hLevy hLK hBV
    hPositiveJumps hDownwardDrift m hM hMPositive F hJumpLaw deathX hX hXCompoundPoisson hLeftX⟩
  intro x hx
  have hK (A B : Set ℝ) : K x A B =
      r * ∑' n : Nat, r^n *
        (∫⁻ z in Icc (0 : ℝ) x,
          ∫⁻ j in Ioi (x-z),
            (Set.indicator {j : ℝ | z+j-x ∈ A ∧ x-z ∈ B}
              (fun _ : ℝ => (1 : ENNReal)) j) ∂F ∂(Nat.rec (Measure.dirac (0 : ℝ)) (fun _ mu => mu.conv F) n)).toReal := by
    unfold K
    simp_rw [hcell]
  refine ⟨(hP x hx).1,(hP x hx).2,(hPass x hx).trans (hK univ univ),?_⟩
  intro A B hA hB
  refine ⟨(hJoint x hx A B hA hB).trans (hK A B),?_⟩
  unfold conditionalRunningSupremumPair
  rw [hJoint x hx A B hA hB,hPass x hx,hK A B,hK univ univ]
