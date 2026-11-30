-- Prove2me | solution 1 for Kyprianou.Ch05.positivePassageMomentDoubleIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:03:00.476439+00:00
-- url     : https://prove2.me/submissions/b0e65fdc-552c-43a5-9097-8307f8cff8ba

import Theorems.hex_56.hex_35.Thm_Kyprianou_Ch05_positivePassageMomentLIntegralV1
import Theorems.hex_74.hex_fd.Thm_Kyprianou_Ch05_unkilledPositivePassageMeasureIdentityV1
import Theorems.hex_c3.hex_fe.Thm_Kyprianou_Ch05_killedSubordinatorPositiveLevyMeasureV1
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- The marked positive passage moment is a double crossing integral. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (x beta gamma : Real) (hx : 0 < x) (hb : 0 ≤ beta) (hg : 0 ≤ gamma)
    (hfin : ∀ᵐ w ∂P, PassageFinite Y death x w) :
    ENNReal.ofReal (jointFirstPassageMoment P Y Yleft death beta gamma x true) =
      ∫⁻ v, ∫⁻ z, if 0 ≤ v ∧ v ≤ x ∧ x < v+z then
        ENNReal.ofReal (Real.exp (-beta*v-gamma*(v+z-x))) else 0 ∂Pi ∂U 0 := by
  classical
  letI : SigmaFinite Pi := (killedSubordinatorPositiveLevyMeasureV1 0 d Pi Phi hTriplet).sigmaFinite
  rw [positivePassageMomentLIntegralV1 P Y Yleft death hKilled hLeft x beta gamma hx hb hg hfin,
    unkilledPositivePassageMeasureIdentityV1 P Y Yleft death d Pi Phi U hKilled hTriplet
      hLaplaceLaw hLeft hPotential x hx hfin]
  let C : Set (Real × Real) := {p | 0 ≤ p.1 ∧ p.1 ≤ x ∧ x < p.1+p.2}
  let f : Real × Real → ENNReal := fun p =>
    ENNReal.ofReal (Real.exp (-beta*(x-p.2)-gamma*p.1))
  let T : Real × Real → Real × Real := fun p => (p.2-(x-p.1),x-p.1)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hT : Measurable T := by dsimp [T]; fun_prop
  have hC : MeasurableSet C := (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))
  change (∫⁻ p, f p ∂Measure.map T (((U 0).prod Pi).restrict C)) = _
  rw [lintegral_map hf hT,← lintegral_indicator hC]
  have hm : Measurable (C.indicator (fun p => f (T p))) := (hf.comp hT).indicator hC
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro v
  apply lintegral_congr
  intro z
  by_cases h : 0 ≤ v ∧ v ≤ x ∧ x < v+z
  · rw [indicator_of_mem (show (v,z) ∈ C from h),if_pos h]
    dsimp [f,T]
    congr 2
    ring
  · rw [indicator_of_notMem (show (v,z) ∉ C from h),if_neg h]
