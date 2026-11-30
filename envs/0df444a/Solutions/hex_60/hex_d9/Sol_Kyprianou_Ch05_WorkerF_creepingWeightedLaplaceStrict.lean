-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.creepingWeightedLaplaceStrict
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:29:26.220082+00:00
-- url     : https://prove2.me/submissions/7c323aa4-cfe1-4872-a457-327163a50101

import Theorems.hex_d8.hex_ff.Thm_Kyprianou_Ch05_creepingProbabilityPositivePartMeasurableV1
import Theorems.hex_0e.hex_cc.Thm_Kyprianou_Ch05_creepingPassagePartitionGeneralV1
import Theorems.hex_67.hex_44.Thm_Kyprianou_Ch05_creepingWeightedMassBalanceV1
import Theorems.hex_dd.hex_70.Thm_Kyprianou_Ch05_creepingLaplaceBalanceCancelV1
import Theorems.hex_65.hex_6b.Thm_Kyprianou_Ch05_WorkerF_jumpDeficitLaplaceGeneral
import Theorems.hex_a9.hex_e0.Thm_Kyprianou_Ch05_jumpKernelWeightedLaplaceV1
import Theorems.hex_6b.hex_2b.Thm_Kyprianou_Ch05_killedPotentialRestrictedPositiveOfStrictMonoV1
import Theorems.hex_7d.hex_ce.Thm_Kyprianou_Ch05_potentialSigmaFiniteOfFiniteLaplaceV1
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform
import Theorems.hex_c3.hex_fe.Thm_Kyprianou_Ch05_killedSubordinatorPositiveLevyMeasureV1
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_60.hex_27.Thm_AvramDividend_Classical_positiveLaplace_cumulative_measure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Laplace mass balance and the triplet identity determine the exact creeping transform. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hStrict : ∀ᵐ w ∂P, StrictMono (fun t : NNReal => Y t w))
    (hPositive : ∀ θ : ℝ, 0 < θ → 0 < Phi θ)
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hBalance : ∀ x : ℝ, 0 ≤ x →
      P {w | PassageFinite Y death x w} + ENNReal.ofReal eta * U 0 (Iic x) = 1) :
    ∀ θ : ℝ, 0 < θ →
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (creepingProbability P Y death x) *
        ENNReal.ofReal (Real.exp (-θ*x)) ∂volume) =
      ENNReal.ofReal d * (∫⁻ z in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-θ*z)) ∂U 0) := by
  intro θ hθ
  have hp := hPositive 1 zero_lt_one
  have he := killedPotential_laplaceTransform P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw U hPotential 0 le_rfl 1 (by norm_num)
  have hfin : (∫⁻ z, ENNReal.ofReal (Real.exp (-z)) ∂U 0) < ⊤ := by
    have he' : (∫⁻ z, ENNReal.ofReal (Real.exp (-z)) ∂U 0) =
        (ENNReal.ofReal (Phi 1))⁻¹ := by simpa using he
    rw [he']
    exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hp)
  letI : SigmaFinite (U 0) := potentialSigmaFiniteOfFiniteLaplaceV1 (U 0) hfin
  letI : SigmaFinite Pi :=
    (killedSubordinatorPositiveLevyMeasureV1 eta d Pi Phi hTriplet).sigmaFinite
  have hr := killedPotentialRestrictedPositiveOfStrictMonoV1 P Y death eta
    hKilled hStrict U hPotential
  have hu : ∀ᵐ v ∂U 0, 0 < v := by
    rw [← hr]
    exact ae_restrict_mem measurableSet_Ioi
  have hpi : ∀ᵐ z ∂Pi, 0 < z :=
    (measure_eq_zero_iff_ae_notMem.mp hTriplet.2.2.1).mono (fun z hz => lt_of_not_ge hz)
  have hneg : U 0 (Iio 0) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact hu.mono fun z hz hz' => (not_lt_of_ge hz.le) hz'
  let c : ℝ → ENNReal := fun x => ENNReal.ofReal
    (if 0 < x then creepingProbability P Y death x else 0)
  let j : ℝ → ENNReal := fun x => jumpPotentialKernel (U 0) Pi x (Ioi 0) (Icc 0 x)
  have hc : Measurable c := ENNReal.measurable_ofReal.comp
    (creepingProbabilityPositivePartMeasurableV1 P Y death eta hKilled)
  have hbal (x : ℝ) (hx : 0 < x) : c x + j x + ENNReal.ofReal eta * U 0 (Iic x) = 1 := by
    dsimp [c,j]
    rw [if_pos hx,creepingPassagePartitionGeneralV1 P Y Yleft death eta d Pi Phi
      hKilled hTriplet hLaplaceLaw hLeft U hPotential x hx]
    exact hBalance x hx.le
  have h := creepingWeightedMassBalanceV1 (U 0) c j eta θ hc hθ hbal
  have hJ := jumpKernelWeightedLaplaceV1 (U 0) Pi hu hpi θ hθ
  obtain ⟨hj,hD⟩ := WorkerF.jumpDeficitLaplaceGeneral P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw θ hθ
  have hL : (∫⁻ z, ENNReal.ofReal (Real.exp (-θ*z)) ∂U 0) =
      (ENNReal.ofReal (Phi θ))⁻¹ := by
    simpa using killedPotential_laplaceTransform P Y death eta d Pi Phi
      hKilled hTriplet hLaplaceLaw U hPotential 0 le_rfl θ hθ.le
  have hK : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal eta * U 0 (Iic x) *
      ENNReal.ofReal (Real.exp (-θ*x))) =
      ENNReal.ofReal eta * (ENNReal.ofReal (1/θ) * (ENNReal.ofReal (Phi θ))⁻¹) := by
    simp_rw [mul_assoc,mul_comm (U 0 (Iic _)) (ENNReal.ofReal (Real.exp (-θ*_)))]
    rw [lintegral_const_mul _ (by
      apply Measurable.mul (by fun_prop)
      exact (show Monotone (fun x : ℝ => U 0 (Iic x)) from
        fun a b hab => measure_mono (Iic_subset_Iic.mpr hab)).measurable)]
    rw [AvramDividend.Classical.positiveLaplace_cumulative_measure (U 0) θ hθ hneg,hL]
  have hC : (∫⁻ x in Ioi (0 : ℝ), c x * ENNReal.ofReal (Real.exp (-θ*x))) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (creepingProbability P Y death x) *
        ENNReal.ofReal (Real.exp (-θ*x)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    simp [c,show 0 < x from hx]
  change (∫⁻ x in Ioi (0 : ℝ), c x * ENNReal.ofReal (Real.exp (-θ*x))) +
    ((∫⁻ x in Ioi (0 : ℝ), jumpPotentialKernel (U 0) Pi x (Ioi 0) (Icc 0 x) *
      ENNReal.ofReal (Real.exp (-θ*x))) + _) = _ at h
  rw [hJ,hD,hL,hK,hC] at h
  rw [hr,hL]
  exact creepingLaplaceBalanceCancelV1 _ eta d θ (Phi θ) hTriplet.1 hTriplet.2.1
    hθ (hPositive θ hθ) hj h
