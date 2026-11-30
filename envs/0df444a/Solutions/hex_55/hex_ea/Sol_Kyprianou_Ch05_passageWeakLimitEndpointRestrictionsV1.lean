-- Prove2me | solution 1 for Kyprianou.Ch05.passageWeakLimitEndpointRestrictionsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:35:53.398078+00:00
-- url     : https://prove2.me/submissions/bf6966a2-b3bc-44f7-b0d1-a5fb03b2fc7b

import Theorems.hex_38.hex_b8.Thm_Kyprianou_Ch05_weakPassageProbabilityLimitForcesPositiveExponentV1
import Theorems.hex_de.hex_50.Thm_Kyprianou_Ch05_unkilledPassageAEFromPositiveLaplaceV1
import Theorems.hex_72.hex_c8.Thm_Kyprianou_Ch05_unkilledFinitePassagePairAEMeasurableV1
import Theorems.hex_c3.hex_1e.Thm_Kyprianou_Ch05_unkilledFinitePassageBoundaryAEV1
import Theorems.hex_c9.hex_57.Thm_Kyprianou_Ch05_exercise57IndexZeroLimitV1
import Theorems.hex_a1.hex_2f.Thm_Kyprianou_Ch05_exercise57IndexOneLimitV1
import Theorems.hex_be.hex_d6.Thm_Kyprianou_Ch05_zeroIndexEscapingOvershootNoWeakLimitV1
import Theorems.hex_d9.hex_38.Thm_Kyprianou_Ch05_oneIndexConcentratingPassageWeakLimitDiracV1
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

open Set
open scoped Topology Classical
/-- The endpoint limits exclude zero and restrict one to a Dirac law. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)     (atZero : Bool) (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    (hW : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (fun x => ∫ w in {w : Omega | PassageFinite Y death x w},
        f (Yleft (passageFiniteTime Y death x w) w / x,
          passageOvershoot Y death x w / x) ∂P)
        (if atZero then atTop else nhdsWithin (0 : Real) (Ioi 0))
        (nhds (∫ z, f z ∂mu))) :
    (¬ (if atZero then RegularlyVaryingAtZero Phi 0 else RegularlyVaryingAtInfinity Phi 0)) ∧
    ((if atZero then RegularlyVaryingAtZero Phi 1 else RegularlyVaryingAtInfinity Phi 1) →
      mu = Measure.dirac (1,0)) := by
  let l : Filter Real := if atZero then atTop else nhdsWithin 0 (Ioi 0)
  haveI : NeBot l := by cases atZero <;> dsimp [l] <;> infer_instance
  have hp : ∀ᶠ x in l, 0 < x := by
    cases atZero
    · exact self_mem_nhdsWithin
    · exact eventually_gt_atTop 0
  have h1 := weakPassageProbabilityLimitForcesPositiveExponentV1 P Y Yleft death d Pi Phi
    hKilled hTriplet hLaplaceLaw l hp mu hW
  let Z := fun x w => (Yleft (passageFiniteTime Y death x w) w / x,
    passageOvershoot Y death x w / x)
  have hF (x : Real) := unkilledPassageAEFromPositiveLaplaceV1 P Y death Phi hKilled hLaplaceLaw h1 x
  have hM : ∀ᶠ x in l, AEMeasurable (Z x) P := by
    filter_upwards [hp] with x hx
    have hm := unkilledFinitePassagePairAEMeasurableV1 P Y Yleft death hKilled hLeft x hx (hF x)
    apply ((by fun_prop : Measurable (fun z : Real × Real => (1-z.2,z.1))).comp_aemeasurable hm).congr
    exact Eventually.of_forall fun w => by
      dsimp [Function.comp_def,Z,passageUndershoot]
      congr 1
      field_simp [hx.ne'] <;> ring
  have hW' (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
      Tendsto (fun x => ∫ w, f (Z x w) ∂P) l (nhds (∫ z, f z ∂mu)) := by
    apply (hW f hf).congr'
    filter_upwards [hp] with x hx
    have hm : ∀ᵐ w ∂P, w ∈ ({w : Omega | PassageFinite Y death x w} : Set Omega) := hF x
    rw [Measure.restrict_eq_self_of_ae_mem hm]
  have hnn : ∀ᶠ x in l, ∀ᵐ w ∂P, 0 ≤ (Z x w).2 := by
    filter_upwards [hp] with x hx
    have hB := unkilledFinitePassageBoundaryAEV1 P Y Yleft death hKilled hLeft x hx
    filter_upwards [hF x,hB] with w hw hb
    exact div_nonneg (sub_nonneg.mpr (hb hw).2.1) hx.le
  constructor
  · intro hRV
    have hh := (exercise57IndexZeroLimitV1 P Y Yleft death d Pi Phi U hKilled hTriplet
      hLaplaceLaw hPotential hLeft atZero hRV).2
    apply zeroIndexEscapingOvershootNoWeakLimitV1 P Z l mu hM hW'
    intro M hMp
    apply (hh M hMp).congr'
    filter_upwards [hp] with x hx
    congr 1
    apply measure_congr
    filter_upwards [hF x] with w hw
    change (PassageFinite Y death x w ∧ _) = _
    rw [eq_true hw,true_and]
    rfl
  · intro hRV
    apply oneIndexConcentratingPassageWeakLimitDiracV1 P Z l mu hM hnn hW'
    intro e he
    apply (exercise57IndexOneLimitV1 P Y Yleft death d Pi Phi U hKilled hTriplet
      hLaplaceLaw hPotential hLeft atZero hRV e he).congr'
    filter_upwards [hp] with x hx
    congr 1
    apply measure_congr
    filter_upwards [hF x] with w hw
    change (PassageFinite Y death x w ∧ _) = _
    rw [eq_true hw,true_and]
    rfl
