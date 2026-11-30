-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.positiveAlphaCreepingPositiveDrift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:29:22.715052+00:00
-- url     : https://prove2.me/submissions/4fcae762-3000-41ff-b64b-d65f2cf287c8

import Theorems.hex_0c.hex_09.Thm_Kyprianou_Ch05_WorkerF_killedLeftLimitVersionExists
import Theorems.hex_3a.hex_5b.Thm_Kyprianou_Ch05_WorkerF_killedMassBalanceFromTail
import Theorems.hex_80.hex_ec.Thm_Kyprianou_Ch05_WorkerF_creepingOccupationStrict
import Theorems.hex_16.hex_63.Thm_Kyprianou_Ch05_WorkerF_occupationIdentityWindows
import Theorems.hex_b9.hex_e5.Thm_Kyprianou_Ch05_WorkerF_creepingMarkovSandwichStrict
import Theorems.hex_60.hex_90.Thm_Kyprianou_Ch05_WorkerF_creepingNearOneFiniteActivity
import Theorems.hex_9e.hex_42.Thm_Kyprianou_Ch05_WorkerF_abstractAtomRatio
import Theorems.hex_bf.hex_76.Thm_Kyprianou_Ch05_WorkerF_conditionalCreepingRatio
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform
import Theorems.hex_71.hex_5f.Thm_Kyprianou_Ch05_exercise58_crossingProbability
import Theorems.hex_50.hex_89.Thm_Kyprianou_Ch05_killedSubordinatorStrictMonoPositiveDriftV1
import Theorems.hex_6b.hex_2b.Thm_Kyprianou_Ch05_killedPotentialRestrictedPositiveOfStrictMonoV1
import Theorems.hex_0e.hex_cc.Thm_Kyprianou_Ch05_creepingPassagePartitionGeneralV1
import Theorems.hex_88.hex_4a.Thm_Kyprianou_Ch05_creepingProbabilityRangeV1
import Theorems.hex_d8.hex_ff.Thm_Kyprianou_Ch05_creepingProbabilityPositivePartMeasurableV1
import Theorems.hex_33.hex_56.Thm_Kyprianou_Ch05_creepingEquivalenceDensity
import Theorems.hex_1d.hex_8d.Thm_Kyprianou_Ch05_creepingProbabilityContinuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05
open Set
open scoped Topology

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d alpha : Real) (Pi : Measure Real)
    (Phi : Real → Real) (U : Real → Measure Real)
    (hEta : 0 < eta)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
         Real.exp (-(t : Real) * (Phi theta-eta)))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hClassL : IsTailRatioClassL (U 0) alpha)
    (hExtMoment : IntegrableOn
      (fun z : Real => Real.exp (alpha*z)-1) (Set.Ioi 0) Pi)
    (hExtendedPhi : Phi (-alpha) = eta-d*alpha +
      ∫ z in Set.Ioi (0 : Real),
         (1-Real.exp (alpha*z)) ∂Pi)
 :
  (0 < d → 0 < alpha →
       Tendsto
         (fun x : Real =>
           (P {omega : Omega |
             PassageFinite Y death x omega ∧
             passageOvershoot Y death x omega = 0}).toReal /
             (P {omega : Omega |
                 PassageFinite Y death x omega}).toReal)
         atTop (nhds (d*alpha/eta)))
 := by
  intro hd ha
  let p := creepingProbability P Y death
  let H : ℝ → ℝ := fun x => (U 0 (Ioi x)).toReal
  haveI : IsFiniteMeasure (U 0) := ⟨hClassL.2.2.1⟩
  obtain ⟨Yleft,hLeft⟩ := WorkerF.killedLeftLimitVersionExists P Y death eta hKilled
  have hStrict := killedSubordinatorStrictMonoPositiveDriftV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hd
  have hA (b : ℝ) (hb : 0 ≤ b) :
      0 ≤ ∫ z in Ioi (0 : ℝ), 1-Real.exp (-b*z) ∂Pi := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ioi (a := (0 : ℝ)))] with z hz
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hz.le))
  have hPos : eta < Phi 1 := by
    rw [hTriplet.2.2.2.2 1 zero_le_one]
    linarith [hA 1 zero_le_one]
  have hPhi (b : ℝ) (hb : 0 < b) : 0 < Phi b := by
    rw [hTriplet.2.2.2.2 b hb.le]
    linarith [mul_nonneg hd.le hb.le,hA b hb.le]
  have hPhi0 : Phi 0 = eta := by rw [hTriplet.2.2.2.2 0 le_rfl]; simp
  have hMass : U 0 univ = (ENNReal.ofReal eta)⁻¹ := by
    simpa [hPhi0] using killedPotential_laplaceTransform P Y death eta d Pi Phi
      hKilled hTriplet hLaplaceLaw U hPotential 0 le_rfl 0 le_rfl
  have hcross := exercise58_crossingProbability P Y death eta d alpha Pi Phi U hEta
    hKilled hTriplet hLaplaceLaw hPotential hClassL hExtMoment hExtendedPhi
  have hbal := WorkerF.killedMassBalanceFromTail (U 0) eta hEta hMass
    (fun x => P {w | PassageFinite Y death x w}) (fun _ => measure_ne_top P _) hcross
  have hOcc := WorkerF.creepingOccupationStrict P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hStrict hPhi U hPotential hbal
  have hRange (x : ℝ) (_ : 0 < x) : 0 ≤ p x ∧ p x ≤ 1 :=
    creepingProbabilityRangeV1 P Y death x
  have hWin := WorkerF.occupationIdentityWindows (U 0) p d hd.le hRange
    (creepingProbabilityPositivePartMeasurableV1 P Y death eta hKilled) hOcc
  have hM := WorkerF.creepingMarkovSandwichStrict P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hStrict hPos
  have hNear : Tendsto p (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    by_cases hInf : Pi (Ioi (0 : ℝ)) = ⊤
    · obtain ⟨u,_,hu,_,hpu⟩ := (creepingEquivalenceDensity P Y Yleft death eta d Pi Phi
        hKilled hTriplet hLaplaceLaw hLeft hInf U hPotential).2 hd
      have hsome : ∃ x : ℝ, 0 < x ∧ 0 < p x := by
        refine ⟨1,zero_lt_one,?_⟩
        change 0 < creepingProbability P Y death 1
        rw [hpu 1 zero_lt_one]
        exact mul_pos hd (hu 1 zero_lt_one)
      exact (creepingProbabilityContinuous P Y Yleft death eta d Pi Phi
        hKilled hTriplet hLaplaceLaw hLeft hInf hsome).1
    · have hRest := killedPotentialRestrictedPositiveOfStrictMonoV1 P Y death eta
        hKilled hStrict U hPotential
      have hV0 : U 0 (Iic (0 : ℝ)) = 0 := by
        rw [← hRest,Measure.restrict_apply measurableSet_Iic]
        have he : Iic (0 : ℝ) ∩ Ioi 0 = ∅ := by
          ext z
          simp only [mem_inter_iff,mem_Iic,mem_Ioi,mem_empty_iff_false,iff_false]
          exact fun h => (not_lt_of_ge h.1) h.2
        rw [he,measure_empty]
      apply WorkerF.creepingNearOneFiniteActivity (U 0) Pi eta hEta.le p hRange hV0 hInf
      intro x hx
      change ENNReal.ofReal (creepingProbability P Y death x) + _ + _ = _
      rw [creepingPassagePartitionGeneralV1 P Y Yleft death eta d Pi Phi
        hKilled hTriplet hLaplaceLaw hLeft U hPotential x hx]
      exact hbal x hx.le
  have hRatio := WorkerF.abstractAtomRatio p H d alpha hClassL.2.2.2.2.1
    hClassL.2.2.2.2.2 (fun t ht => (hRange t ht).1)
    (fun x y hx hy => (hM x y hx hy).1) hNear
    (fun x y hx hxy => (hWin x y hx hxy).1)
    (fun x y hx hxy => (hWin x y hx hxy).2)
  exact WorkerF.conditionalCreepingRatio p H
    (fun x => (P {w | PassageFinite Y death x w}).toReal) d alpha eta hEta
    ((eventually_ge_atTop (0 : ℝ)).mono fun x hx => hcross x hx) hRatio
