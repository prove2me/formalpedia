-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledPositivePassageMeasureIdentityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:33:41.781052+00:00
-- url     : https://prove2.me/submissions/f51f8dba-4b99-4156-b337-6c591b2844dc

import Theorems.hex_a1.hex_d3.Thm_Kyprianou_Ch05_markedJumpKernelProductMeasureV1
import Theorems.hex_ea.hex_1f.Thm_Kyprianou_Ch05_markedJumpKernelSupportIntersectV1
import Theorems.hex_af.hex_23.Thm_Kyprianou_Ch05_markedPositivePassageNullMeasurableV1
import Theorems.hex_72.hex_c8.Thm_Kyprianou_Ch05_unkilledFinitePassagePairAEMeasurableV1
import Theorems.hex_fc.hex_56.Thm_Kyprianou_Ch05_killedJointPassageKernel
import Theorems.hex_c3.hex_fe.Thm_Kyprianou_Ch05_killedSubordinatorPositiveLevyMeasureV1
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Finite positive passage marks have the restricted crossing-product law. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (x : Real) (hx : 0 < x) (hfin : ∀ᵐ w ∂P, PassageFinite Y death x w) :
    Measure.map (fun w : Omega => (passageOvershoot Y death x w,
      passageUndershoot Y Yleft death x w)) (P.restrict {w : Omega | PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧
      passageUndershoot Y Yleft death x w ∈ Icc 0 x}) =
      Measure.map (fun p : Real × Real => (p.2-(x-p.1),x-p.1))
        (((U 0).prod Pi).restrict {p : Real × Real | 0 ≤ p.1 ∧ p.1 ≤ x ∧ x < p.1+p.2}) := by
  classical
  letI : SigmaFinite Pi := (killedSubordinatorPositiveLevyMeasureV1 0 d Pi Phi hTriplet).sigmaFinite
  let E : Set Omega := {w : Omega | PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧
      passageUndershoot Y Yleft death x w ∈ Icc 0 x}
  let Z : Omega → Real × Real := fun w => (passageOvershoot Y death x w,
    passageUndershoot Y Yleft death x w)
  have hm0 := unkilledFinitePassagePairAEMeasurableV1 P Y Yleft death hKilled hLeft x hx hfin
  have hm : AEMeasurable Z P := by
    apply ((by fun_prop : Measurable (fun p : Real × Real => (p.1*x,p.2*x))).comp_aemeasurable hm0).congr
    exact Eventually.of_forall fun w => by
      dsimp [Z]
      simp only [div_mul_cancel₀ _ hx.ne']
  have hE : NullMeasurableSet E P := by
    simpa only [E,mem_Ioi, ← and_assoc, and_self] using
      markedPositivePassageNullMeasurableV1 P Y Yleft death hKilled hLeft x hx
        (Ioi 0) (Icc 0 x) measurableSet_Ioi measurableSet_Icc Subset.rfl Subset.rfl
  change Measure.map Z (P.restrict E) = _
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply_of_aemeasurable hm.restrict (hA.prod hB),Measure.restrict_apply₀' hE,
    markedJumpKernelProductMeasureV1 (U 0) Pi x A B hA hB,
    markedJumpKernelSupportIntersectV1 (U 0) Pi x A B]
  rw [← killedJointPassageKernel P Y Yleft death 0 d Pi Phi hKilled hTriplet
    (by simpa only [sub_zero] using hLaplaceLaw) hLeft U hPotential x hx _ _
      (hA.inter measurableSet_Ioi) (hB.inter measurableSet_Icc) inter_subset_right inter_subset_right]
  congr 1
  ext w
  simp only [E,Z,positiveJointPassageLaw,mem_inter_iff,mem_preimage,mem_prod,mem_setOf_eq,
    mem_Ioi,and_assoc]
  tauto
