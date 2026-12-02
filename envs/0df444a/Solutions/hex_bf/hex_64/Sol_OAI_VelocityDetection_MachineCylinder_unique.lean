-- Prove2me | solution 1 for OAI.VelocityDetection.MachineCylinder.unique
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T09:45:50.946605+00:00
-- url     : https://prove2.me/submissions/d59d4e1f-848f-441c-8541-107edf60b9c6

import Mathlib
import Definitions.hex_94.hex_e7.Def_NavierStokesVelocity
import Definitions.hex_c7.hex_42.Def_OAIQ539Nsv002
import Theorems.hex_11.hex_cc.Thm_OAI_VelocityDetection_MildScalar_hasDerivWithinAt_globalJets

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_ClmDerivWithin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

theorem clm_derivWithin {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) {f : ℝ → A} {f' : A} {t : ℝ} {s : Set ℝ}
    (h : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun r => L (f r)) (L f') s t :=
  L.hasFDerivAt.comp_hasDerivWithinAt t h

end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Model
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection
open scoped BigOperators Topology ContDiff
open Set Function Filter

theorem triangular_reduction (ν : ℝ) (a : VectorField 2) (w h : ScalarField 2)
    (ha : ∀ t, 0 ≤ t → ∀ x, divergence a t x = 0)
    (hw : ∀ t, 0 ≤ t → ∀ x,
      timeD w t x + advection a w t x = ν * laplacian w t x + h t x)
    (ha0 : ∀ x, a 0 x = 0) (hw0 : ∀ x, w 0 x = 0) :
    NavierStokes ν (liftVelocity a w) 0 (triangularForce ν a h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x i
    fin_cases i
    · change timeD (liftScalar (fun s y => a s y 0)) t x +
          advection (liftVelocity a w) (liftScalar (fun s y => a s y 0)) t x =
          -spatialD 0 0 t x + ν * laplacian (liftScalar (fun s y => a s y 0)) t x +
            horizontalResidual ν a t (horizontal x) 0
      simp only [timeD_lift, spatialD_zero, advection_lift, laplacian_lift]
      simp [liftScalar, horizontalResidual]
    · change timeD (liftScalar (fun s y => a s y 1)) t x +
          advection (liftVelocity a w) (liftScalar (fun s y => a s y 1)) t x =
          -spatialD 1 0 t x + ν * laplacian (liftScalar (fun s y => a s y 1)) t x +
            horizontalResidual ν a t (horizontal x) 1
      simp only [timeD_lift, spatialD_zero, advection_lift, laplacian_lift]
      simp [liftScalar, horizontalResidual]
    · change timeD (liftScalar w) t x +
          advection (liftVelocity a w) (liftScalar w) t x =
          -spatialD 2 0 t x + ν * laplacian (liftScalar w) t x + h t (horizontal x)
      simpa only [timeD_lift, advection_lift, laplacian_lift, spatialD_zero,
        Pi.zero_apply, neg_zero, zero_add, liftScalar] using hw t ht (horizontal x)
  · intro t ht x
    simpa only [divergence_lift, liftScalar] using ha t ht (horizontal x)
  · intro x
    ext i
    fin_cases i <;> simp [liftVelocity, ha0, hw0]

end VelocityDetection
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpace
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem coeFn_toL2 {n : ℕ} (v : compatible n) :
    (fun X => toL2 n v X) =ᵐ[volume] (fun X => v.val.1 X) := by
  exact (member_memLp v).coeFn_toLp

end VelocityDetection.TailSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_JointCalculus
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.JointCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem timeD_eq {n : ℕ} {f : ScalarField n}
    (hf : ContDiff ℝ ∞ (uncurry f)) {t : ℝ} (ht : 0 ≤ t) (X : Coord n) :
    timeD f t X = dAlong (1, 0) (uncurry f) (t, X) := by
  have hline : HasDerivAt (fun s => f s X) (dAlong (1, 0) (uncurry f) (t, X)) t := by
    simpa only [comp_def, dAlong, uncurry_apply_pair, id_eq] using
      ((hf.differentiable (by simp) (t, X)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t X)))
  exact hline.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)

theorem residual_eq_horizontalResidual (ν : ℝ) {a : VectorField 2}
    (ha : ContDiff ℝ ∞ (uncurry a)) {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    residual ν (uncurry a) (t, X) = horizontalResidual ν a t X := by
  ext i
  have h (j : Fin 2) : ContDiff ℝ ∞ (uncurry (fun t X => a t X j)) :=
    (contDiff_apply ℝ ℝ j).comp ha
  have heq (j : Fin 2) : uncurry (spatialD j (fun t X => a t X i)) =
      dAlong (0, Pi.single j 1) (fun p => a p.1 p.2 i) :=
    funext fun q => spatialD_eq (h i) j q.1 q.2
  have hs (j : Fin 2) : ContDiff ℝ ∞ (uncurry (spatialD j (fun t X => a t X i))) := by
    rw [heq]; exact contDiff_dAlong _ (h i)
  simp only [horizontalResidual, advection, laplacian, Fin.sum_univ_two,
    timeD_eq (h i) ht, spatialD_eq (h i), spatialD_eq (hs 0), spatialD_eq (hs 1), heq,
    residual]
  rw [show uncurry (fun s y => a s y i) = (fun p : ℝ × Coord 2 => a p.1 p.2 i) from rfl]
  rw [show uncurry a = (fun p : ℝ × Coord 2 => a p.1 p.2) from rfl]
  ring

end VelocityDetection.JointCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_Cylinder
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.Cylinder.split_join _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Cylinder
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem D_mul {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (x : Space) :
    D i (fun y => f y * g y) x = D i f x * g x + f x * D i g x := by
  simp only [D, fderiv_fun_mul (hf x) (hg x), add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem D_sub {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (x : Space) :
    D i (fun y => f y - g y) x = D i f x - D i g x := by
  simp only [D, fderiv_fun_sub (hf x) (hg x), sub_apply]

theorem continuous_D {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (D i f) := (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem contDiff_D {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 1 (D i f) := (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem differential_horizontal {f : Space → ℝ} (hf : Differentiable ℝ f)
    (i : Fin 2) (X : Coord 2) (z : ℝ) :
    fderiv ℝ (fun Y : Coord 2 => f (Y, z)) X (Pi.single i 1) = D i.castSucc f (X, z) := by
  have hp : HasFDerivAt (fun Y : Coord 2 => (Y, z))
      ((ContinuousLinearMap.id ℝ (Coord 2)).prod 0) X :=
    (hasFDerivAt_id X).prodMk (hasFDerivAt_const z X)
  have hh := ((hf (X, z)).hasFDerivAt.comp X hp).fderiv
  change fderiv ℝ (fun Y : Coord 2 => f (Y, z)) X = _ at hh
  rw [hh]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, D]
  congr 1
  fin_cases i <;> simp [frame]
  all_goals ext j; fin_cases j <;> simp

theorem hasDerivAt_vertical {f : Space → ℝ} (hf : Differentiable ℝ f)
    (X : Coord 2) (z : ℝ) :
    HasDerivAt (fun r : ℝ => f (X, r)) (D 2 f (X, z)) z := by
  have hp : HasDerivAt (fun r : ℝ => (X, r)) (0, 1) z :=
    (hasDerivAt_const z X).prodMk (hasDerivAt_id z)
  exact ((hf (X, z)).hasFDerivAt.comp_hasDerivAt z hp)

theorem integral_mul_D {f g : Space → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfp : periodic f) (hgp : periodic g) (i : Fin 3)
    (hfg : Integrable (fun x => f x * g x) measure)
    (hdfg : Integrable (fun x => D i f x * g x) measure)
    (hfdg : Integrable (fun x => f x * D i g x) measure) :
    (∫ x, f x * D i g x ∂measure) = -(∫ x, D i f x * g x ∂measure) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have horiz (j : Fin 2) (hij : i = j.castSucc) :
      (∫ x, f x * D i g x ∂measure) = -(∫ x, D i f x * g x ∂measure) := by
    subst i
    unfold measure at hfg hdfg hfdg ⊢
    rw [integral_prod_symm _ hfdg, integral_prod_symm _ hdfg, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hfg.prod_left_ae, hdfg.prod_left_ae, hfdg.prod_left_ae] with z h0 h1 h2
    have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (v := Pi.single j 1) (f := fun X : Coord 2 => f (X, z))
      (g := fun X : Coord 2 => g (X, z))
      (by simpa only [differential_horizontal hfd] using h1)
      (by simpa only [differential_horizontal hgd] using h2) h0
      (fun X _ => (hfd.comp (differentiable_id.prodMk (differentiable_const z))) X)
      (fun X _ => (hgd.comp (differentiable_id.prodMk (differentiable_const z))) X)
    simpa only [differential_horizontal hfd, differential_horizontal hgd] using hh
  fin_cases i
  · exact horiz 0 rfl
  · exact horiz 1 rfl
  · unfold measure at hfdg hdfg ⊢
    rw [integral_prod _ hfdg, integral_prod _ hdfg, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with X
    have hi1 : IntervalIntegrable (fun z : ℝ => D 2 f (X, z)) volume 0 1 :=
      ((continuous_D hf 2).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun z : ℝ => D 2 g (X, z)) volume 0 1 :=
      ((continuous_D hg 2).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hb1 : f (X, 1) = f (X, 0) := by simpa only [zero_add] using hfp X 0
    have hb2 : g (X, 1) = g (X, 0) := by simpa only [zero_add] using hgp X 0
    have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun z _ => hasDerivAt_vertical hfd X z) (fun z _ => hasDerivAt_vertical hgd X z) hi1 hi2
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
      intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num), hb1, hb2, sub_self, zero_sub] at hh
    exact hh

theorem periodic_D {f : Space → ℝ} (hf : Differentiable ℝ f)
    (hfp : periodic f) (i : Fin 3) : periodic (D i f) := by
  intro X z
  let a : Space := (0, 1)
  have heq : (fun y : Space => f (y + a)) = f := by
    funext ⟨Y, z⟩
    simpa [a] using hfp Y z
  have hh := (hf ((X, z) + a)).hasFDerivAt.comp (X, z)
    ((hasFDerivAt_id (X, z)).add_const a)
  change HasFDerivAt (fun y : Space => f (y + a))
    (fderiv ℝ f ((X, z) + a) ∘L ContinuousLinearMap.id ℝ Space) (X, z) at hh
  rw [heq] at hh
  have hd := hh.fderiv
  simpa [D, a, ContinuousLinearMap.comp_id] using
    (congrArg (fun l : Space →L[ℝ] ℝ => l (frame i)) hd).symm

theorem periodic_sub {f g : Space → ℝ} (hf : periodic f) (hg : periodic g) :
    periodic (fun x => f x - g x) := fun X z => by dsimp only; rw [hf, hg]

theorem integrable_mul_L2 {f g : Space → ℝ}
    (hf : MemLp f 2 measure) (hg : MemLp g 2 measure) :
    Integrable (fun x => f x * g x) measure := hf.integrable_mul hg

theorem integrable_sq_L2 {f : Space → ℝ} (hf : MemLp f 2 measure) :
    Integrable (fun x => (f x)^2) measure := by
  simpa only [sq] using integrable_mul_L2 hf hf

theorem integrable_bdd_mul {a f : Space → ℝ} {B : ℝ}
    (ha : Continuous a) (hb : ∀ x, |a x| ≤ B) (hf : Integrable f measure) :
    Integrable (fun x => a x * f x) measure :=
  hf.bdd_mul ha.aestronglyMeasurable (ae_of_all _ fun x => by simpa using hb x)

theorem integral_transport_energy {e : Space → ℝ} {v : Space → Vect} {B : ℝ}
    (he : ContDiff ℝ 1 e) (hv : ∀ i, ContDiff ℝ 1 (fun x => v x i))
    (hep : periodic e) (hvp : ∀ i, periodic (fun x => v x i))
    (he2 : MemLp e 2 measure) (hDe2 : ∀ i, MemLp (D i e) 2 measure)
    (hvb : ∀ x i, |v x i| ≤ B) (hDvb : ∀ x i, |D i (fun y => v y i) x| ≤ B)
    (hvdiv : ∀ x, div v x = 0) :
    (∫ x, ∑ i, v x i * e x * D i e x ∂measure) = 0 := by
  have hdi (i : Fin 3) : Integrable (fun x => D i (fun y => v y i) x * (e x)^2) measure :=
    integrable_bdd_mul (continuous_D (hv i) i) (fun x => hDvb x i) (integrable_sq_L2 he2)
  have hti (i : Fin 3) : Integrable (fun x => v x i * e x * D i e x) measure := by
    simpa only [mul_assoc] using integrable_bdd_mul (hv i).continuous (fun x => hvb x i)
      (integrable_mul_L2 he2 (hDe2 i))
  have hid (i : Fin 3) :
      2 * (∫ x, v x i * e x * D i e x ∂measure) =
        -(∫ x, D i (fun y => v y i) x * (e x)^2 ∂measure) := by
    have hdsq (x : Space) : D i (fun y => (e y)^2) x = 2 * e x * D i e x := by
      simp only [sq, D_mul (he.differentiable (by norm_num)) (he.differentiable (by norm_num))]
      ring
    have hsqper : periodic (fun x => (e x)^2) := fun X z => by dsimp only; rw [hep]
    have hh := integral_mul_D (hv i) (he.pow 2) (hvp i) hsqper i
      (integrable_bdd_mul (hv i).continuous (fun x => hvb x i) (integrable_sq_L2 he2)) (hdi i)
      (by
        simp_rw [hdsq]
        convert (hti i).const_mul 2 using 1
        all_goals try with_reducible_and_instances rfl
        ext x
        ring)
    simpa only [hdsq, show (fun x => v x i * (2 * e x * D i e x)) =
      (fun x => 2 * (v x i * e x * D i e x)) by funext x; ring,
      integral_const_mul] using hh
  have hi : Integrable (fun x => ∑ i, v x i * e x * D i e x) measure :=
    integrable_finsetSum _ (fun i _ => hti i)
  have hh : 2 * (∫ x, ∑ i, v x i * e x * D i e x ∂measure) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hti i), Finset.mul_sum]
    simp_rw [hid]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hdi i)]
    have hzero : (fun x => ∑ i, D i (fun y => v y i) x * (e x)^2) = (fun _ => 0) := by
      funext x
      rw [← Finset.sum_mul]
      change div v x * (e x)^2 = 0
      rw [hvdiv, zero_mul]
    rw [hzero, integral_zero, neg_zero]
  linarith

theorem integral_pressure_work {e : Space → Vect} {q : Space → ℝ}
    (he : ∀ i, ContDiff ℝ 1 (fun x => e x i)) (hq : ContDiff ℝ 1 q)
    (hep : ∀ i, periodic (fun x => e x i)) (hqp : periodic q)
    (he2 : ∀ i, MemLp (fun x => e x i) 2 measure)
    (hDe2 : ∀ i, MemLp (D i (fun x => e x i)) 2 measure)
    (hq2 : MemLp q 2 measure) (hDq2 : ∀ i, MemLp (D i q) 2 measure)
    (hediv : ∀ x, div e x = 0) :
    (∫ x, ∑ i, e x i * D i q x ∂measure) = 0 := by
  have h1 (i : Fin 3) := integrable_mul_L2 (he2 i) (hDq2 i)
  have h2 (i : Fin 3) := integrable_mul_L2 (hDe2 i) hq2
  rw [integral_finsetSum _ (fun i _ => h1 i)]
  simp_rw [integral_mul_D (he _) hq (hep _) hqp _
    (integrable_mul_L2 (he2 _) hq2) (h2 _) (h1 _)]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => h2 i)]
  have hz : (fun x => ∑ i, D i (fun y => e y i) x * q x) = (fun _ => 0) := by
    funext x
    rw [← Finset.sum_mul]
    change div e x * q x = 0
    rw [hediv, zero_mul]
  rw [hz, integral_zero, neg_zero]

theorem integral_laplacian_energy {e : Space → ℝ}
    (he : ContDiff ℝ 2 e) (hep : periodic e) (he2 : MemLp e 2 measure)
    (hDe2 : ∀ i, MemLp (D i e) 2 measure)
    (hDDe2 : ∀ i, MemLp (D i (D i e)) 2 measure) :
    (∫ x, e x * lap e x ∂measure) = -(∫ x, ∑ i, (D i e x)^2 ∂measure) := by
  have hi (i : Fin 3) := integrable_mul_L2 he2 (hDDe2 i)
  have hi' (i : Fin 3) := integrable_sq_L2 (hDe2 i)
  simp only [lap, Finset.mul_sum, integral_finsetSum _ (fun i _ => hi i)]
  have he1 : ContDiff ℝ 1 e := he.of_le (by norm_num)
  have hid (i : Fin 3) :
      (∫ x, e x * D i (D i e) x ∂measure) = -(∫ x, (D i e x)^2 ∂measure) := by
    simpa only [sq] using integral_mul_D he1 (contDiff_D he i) hep
      (periodic_D (he1.differentiable (by norm_num)) hep i) i
      (integrable_mul_L2 he2 (hDe2 i)) (integrable_mul_L2 (hDe2 i) (hDe2 i)) (hi i)
  simp_rw [hid]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hi' i)]

theorem stretching_bound (e : Vect) (A : Fin 3 → Fin 3 → ℝ) {B : ℝ}
    (_hB : 0 ≤ B) (hA : ∀ i k, |A i k| ≤ B) :
    -(∑ i, ∑ k, e i * e k * A i k) ≤ 3 * B * (∑ i, (e i)^2) := by
  have hb (i k : Fin 3) : -(e i * e k * A i k) ≤ (B / 2) * ((e i)^2 + (e k)^2) := by
    have hy : |e i * e k| ≤ ((e i)^2 + (e k)^2) / 2 := by
      apply abs_le.mpr
      constructor <;> nlinarith only [sq_nonneg (e i - e k), sq_nonneg (e i + e k)]
    calc
      -(e i * e k * A i k) ≤ |e i * e k * A i k| := neg_le_abs _
      _ = |e i * e k| * |A i k| := abs_mul _ _
      _ ≤ (((e i)^2 + (e k)^2) / 2) * B :=
        mul_le_mul hy (hA i k) (abs_nonneg _) (by positivity)
      _ = (B / 2) * ((e i)^2 + (e k)^2) := by ring
  rw [← Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_neg_distrib]
  calc
    ∑ i, ∑ k, -(e i * e k * A i k) ≤
        ∑ i, ∑ k, (B / 2) * ((e i)^2 + (e k)^2) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hb i k
    _ = 3 * B * (∑ i, (e i)^2) := by
      simp only [Fin.sum_univ_three]
      ring

theorem integrable_energy {e : Space → Vect} (h2 : ∀ i, MemLp (fun x => e x i) 2 measure) :
    Integrable (fun x => ∑ i, (e x i)^2) measure :=
  integrable_finsetSum _ (fun i _ => integrable_sq_L2 (h2 i))

theorem energy_nonneg (e : Space → Vect) : 0 ≤ energy e :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem difference_energy_inequality
    {e de v U : Space → Vect} {q : Space → ℝ} {ν B : ℝ}
    (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (he : SliceH2 e) (_hde : ∀ i, MemLp (fun x => de x i) 2 measure)
    (hv : ∀ i, ContDiff ℝ 1 (fun x => v x i))
    (hvp : ∀ i, periodic (fun x => v x i))
    (hU : ∀ i, ContDiff ℝ 1 (fun x => U x i))
    (hq : PressureH1 q)
    (hvb : ∀ x i, |v x i| ≤ B) (hDvb : ∀ x i, |D i (fun y => v y i) x| ≤ B)
    (hDUb : ∀ x i k, |D k (fun y => U y i) x| ≤ B)
    (hvdiv : ∀ x, div v x = 0) (hediv : ∀ x, div e x = 0)
    (hpde : ∀ x i,
      de x i + (∑ k, v x k * D k (fun y => e y i) x) +
        (∑ k, e x k * D k (fun y => U y i) x) =
        -D i q x + ν * lap (fun y => e y i) x) :
    work e de ≤ 3 * B * energy e := by
  have he1 (i : Fin 3) : ContDiff ℝ 1 (fun x => e x i) := (he.smooth i).of_le (by norm_num)
  let tr : Space → ℝ := fun x => ∑ i, ∑ k, v x k * e x i * D k (fun y => e y i) x
  let st : Space → ℝ := fun x => ∑ i, ∑ k, e x i * e x k * D k (fun y => U y i) x
  let pr : Space → ℝ := fun x => ∑ i, e x i * D i q x
  let la : Space → ℝ := fun x => ∑ i, e x i * lap (fun y => e y i) x
  have ht (i k : Fin 3) :
      Integrable (fun x => v x k * e x i * D k (fun y => e y i) x) measure := by
    simpa only [mul_assoc] using integrable_bdd_mul (hv k).continuous (fun x => hvb x k)
      (integrable_mul_L2 (he.square_integrable i) (he.derivative_square_integrable i k))
  have hs (i k : Fin 3) :
      Integrable (fun x => e x i * e x k * D k (fun y => U y i) x) measure := by
    simpa only [mul_comm] using integrable_bdd_mul (continuous_D (hU i) k)
      (fun x => hDUb x i k) (integrable_mul_L2 (he.square_integrable i) (he.square_integrable k))
  have hp (i : Fin 3) := integrable_mul_L2 (he.square_integrable i) (hq.derivative_square_integrable i)
  have hl (i : Fin 3) : Integrable (fun x => e x i * lap (fun y => e y i) x) measure := by
    simp only [lap, Finset.mul_sum]
    exact integrable_finsetSum _ (fun k _ =>
      integrable_mul_L2 (he.square_integrable i) (he.second_square_integrable i k k))
  have hti : Integrable tr measure :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => ht i k))
  have hsi : Integrable st measure :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hs i k))
  have hpi : Integrable pr measure := integrable_finsetSum _ (fun i _ => hp i)
  have hli : Integrable la measure := integrable_finsetSum _ (fun i _ => hl i)
  have htr : (∫ x, tr x ∂measure) = 0 := by
    dsimp [tr]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => ht i k))]
    have hid (i : Fin 3) := integral_transport_energy (he1 i) hv (he.per i) hvp
      (he.square_integrable i) (he.derivative_square_integrable i) hvb hDvb hvdiv
    simp_rw [hid, Finset.sum_const_zero]
  have hpr : (∫ x, pr x ∂measure) = 0 :=
    integral_pressure_work he1 hq.smooth he.per hq.per he.square_integrable
      (fun i => he.derivative_square_integrable i i) hq.square_integrable
      hq.derivative_square_integrable hediv
  have hla : (∫ x, la x ∂measure) ≤ 0 := by
    dsimp [la]
    rw [integral_finsetSum _ (fun i _ => hl i)]
    apply Finset.sum_nonpos
    intro i _
    rw [integral_laplacian_energy (he.smooth i) (he.per i) (he.square_integrable i)
      (he.derivative_square_integrable i) (fun k => he.second_square_integrable i k k)]
    exact neg_nonpos.mpr (integral_nonneg fun x => Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hb : -(∫ x, st x ∂measure) ≤ 3 * B * energy e := by
    rw [← integral_neg, energy, ← integral_const_mul]
    exact integral_mono hsi.neg ((integrable_energy he.square_integrable).const_mul _)
      (fun x => stretching_bound (e x) (fun i k => D k (fun y => U y i) x) hB (hDUb x))
  have hpoint (x : Space) :
      (∑ i, e x i * de x i) = -tr x - st x - pr x + ν * la x := by
    have hcomp (i : Fin 3) :
        e x i * de x i =
          -(∑ k, v x k * e x i * D k (fun y => e y i) x) -
          (∑ k, e x i * e x k * D k (fun y => U y i) x) -
          e x i * D i q x + ν * (e x i * lap (fun y => e y i) x) := by
      have hi := congrArg (fun r : ℝ => e x i * r) (hpde x i)
      simp only [mul_add, Finset.mul_sum, mul_neg] at hi
      have hswap : (∑ k, e x i * (v x k * D k (fun y => e y i) x)) =
          (∑ k, v x k * e x i * D k (fun y => e y i) x) := by
        apply Finset.sum_congr rfl; intro k _; ring
      simp_rw [hswap, ← mul_assoc] at hi
      simp only [lap, Fin.sum_univ_three] at hi ⊢
      nlinarith only [hi]
    simp only [hcomp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum, tr, st, pr, la]
  have hw : work e de = -(∫ x, st x ∂measure) + ν * (∫ x, la x ∂measure) := by
    change (∫ x, (∑ i, e x i * de x i) ∂measure) = _
    simp_rw [hpoint]
    rw [integral_add (f := fun x => -tr x - st x - pr x) (g := fun x => ν * la x)
        ((hti.neg.sub hsi).sub hpi) (hli.const_mul _),
      integral_sub (f := fun x => -tr x - st x) (g := pr) (hti.neg.sub hsi) hpi,
      integral_sub (f := fun x => -tr x) (g := st) hti.neg hsi, integral_neg,
      integral_const_mul, htr, hpr]
    ring
  rw [hw]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hν hla)).trans hb

theorem energy_eq_L2 (e : Space → Vect) (E : Fin 3 → L2Space)
    (hE : ∀ i, (fun x => E i x) =ᵐ[measure] (fun x => e x i)) :
    energy e = ∑ i, ‖E i‖^2 := by
  have h2 (i : Fin 3) : MemLp (fun x => e x i) 2 measure := (memLp_congr_ae (hE i)).mp (Lp.memLp (E i))
  rw [energy, integral_finsetSum _ (fun i _ => integrable_sq_L2 (h2 i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hE i] with x hx
  simp [hx, sq]

theorem work_eq_L2 (e g : Space → Vect) (E G : Fin 3 → L2Space)
    (hE : ∀ i, (fun x => E i x) =ᵐ[measure] (fun x => e x i))
    (hG : ∀ i, (fun x => G i x) =ᵐ[measure] (fun x => g x i)) :
    work e g = ∑ i, inner ℝ (E i) (G i) := by
  have he (i : Fin 3) : MemLp (fun x => e x i) 2 measure := (memLp_congr_ae (hE i)).mp (Lp.memLp (E i))
  have hg (i : Fin 3) : MemLp (fun x => g x i) 2 measure := (memLp_congr_ae (hG i)).mp (Lp.memLp (G i))
  rw [work, integral_finsetSum _ (fun i _ => integrable_mul_L2 (he i) (hg i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hE i, hG i] with x hx hy
  simp [hx, hy, mul_comm]

theorem energy_hasDerivWithinAt {e de : ℝ → Space → Vect}
    {E dE : ℝ → Fin 3 → L2Space} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (hE : ∀ t ∈ s, ∀ i, (fun x => E t i x) =ᵐ[measure] (fun x => e t x i))
    (hdE : ∀ i, (fun x => dE t i x) =ᵐ[measure] (fun x => de t x i))
    (hder : ∀ i, HasDerivWithinAt (fun t => E t i) (dE t i) s t) :
    HasDerivWithinAt (fun t => energy (e t)) (2 * work (e t) (de t)) s t := by
  have hh := HasDerivWithinAt.sum (u := Finset.univ) (fun i _ => (hder i).norm_sq)
  simp only [← Finset.mul_sum] at hh
  rw [← work_eq_L2 (e t) (de t) (E t) (dE t) (hE t ht) hdE] at hh
  exact hh.congr (fun r hr => energy_eq_L2 (e r) (E r) (hE r hr))
    (energy_eq_L2 (e t) (E t) (hE t ht))

theorem continuousOn_energy {e : ℝ → Space → Vect} {E : ℝ → Fin 3 → L2Space}
    {s : Set ℝ} (hc : ∀ i, ContinuousOn (fun t => E t i) s)
    (hE : ∀ t ∈ s, ∀ i, (fun x => E t i x) =ᵐ[measure] (fun x => e t x i)) :
    ContinuousOn (fun t => energy (e t)) s := by
  have hh := continuousOn_finsetSum Finset.univ (fun i _ => (hc i).norm.pow 2)
  exact hh.congr (fun t ht => energy_eq_L2 (e t) (E t) (hE t ht))

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CylinderEnergy
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.Cylinder.split_join _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Cylinder
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem periodic_eq_zero_of_ae {f : Space → ℝ} (hf : Continuous f) (hp : periodic f)
    (hz : f =ᵐ[measure] 0) : ∀ x, f x = 0 := by
  have ha : ∀ᵐ X : Coord 2 ∂volume, ∀ z : ℝ, f (X,z) = 0 := by
    have hh := Measure.ae_ae_of_ae_prod hz
    filter_upwards [hh] with X hX
    have hI : EqOn (fun z : ℝ => f (X,z)) 0 (Ioc 0 1) :=
      Measure.eqOn_Ioc_of_ae_eq volume hX (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
        continuousOn_const
    have h0 : f (X,0) = 0 := by
      have h1 := hI (show (1 : ℝ) ∈ Ioc 0 1 by norm_num)
      have hp' : f (X,1) = f (X,0) := by simpa only [zero_add] using hp X 0
      simpa only [Pi.zero_apply, hp'] using h1
    intro z
    have hper : Function.Periodic (fun z => f (X,z)) 1 := hp X
    have hfrac : f (X,Int.fract z) = f (X,z) := by
      simpa only [Int.fract, mul_one] using hper.sub_int_mul_eq (x := z) (Int.floor z)
    rw [← hfrac]
    rcases eq_or_lt_of_le (Int.fract_nonneg z) with h | h
    · rw [← h]; exact h0
    · exact hI ⟨h, (Int.fract_lt_one z).le⟩
  rintro ⟨X,z⟩
  have hae : (fun X : Coord 2 => f (X,z)) =ᵐ[volume] 0 := ha.mono (fun X hX => hX z)
  have heq := Measure.eq_of_ae_eq hae (hf.comp (continuous_id.prodMk continuous_const)) continuous_const
  exact congrFun heq X

theorem eq_zero_of_energy_zero {e : Space → Vect} (he : ∀ i, Continuous (fun x => e x i))
    (hp : ∀ i, periodic (fun x => e x i)) (h2 : ∀ i, MemLp (fun x => e x i) 2 measure)
    (hz : energy e = 0) : ∀ x, e x = 0 := by
  let E : Fin 3 → L2Space := fun i => (h2 i).toLp (fun x => e x i)
  have hE (i : Fin 3) : (fun x => E i x) =ᵐ[measure] (fun x => e x i) := (h2 i).coeFn_toLp
  have hsum : ∑ i, ‖E i‖^2 = 0 := (energy_eq_L2 e E hE).symm.trans hz
  have hnorm (i : Fin 3) : E i = 0 := by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖E j‖)).mp hsum i (Finset.mem_univ i)
    apply norm_eq_zero.mp
    nlinarith only [hsq, norm_nonneg (E i)]
  intro x
  ext i
  exact periodic_eq_zero_of_ae (he i) (hp i)
    ((hE i).symm.trans (by simpa only [hnorm i] using Lp.coeFn_zero ℝ 2 measure)) x

theorem energy_gronwall_zero {F F' : ℝ → ℝ} {C T : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn F (Icc 0 T))
    (hder : ∀ t ∈ Ioo 0 T, HasDerivAt F (F' t) t)
    (hb : ∀ t ∈ Ioo 0 T, F' t ≤ C * F t) (h0 : F 0 = 0)
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ F t) : ∀ t ∈ Icc 0 T, F t = 0 := by
  let G : ℝ → ℝ := fun t => Real.exp (-C * t) * F t
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt G (Real.exp (-C*t) * (F' t - C * F t)) t := by
    apply (((hasDerivAt_id t).const_mul (-C)).exp.mul (hder t ht)).congr_deriv
    dsimp only [id]
    ring
  have hG : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hb t ht))
  intro t ht
  have hle := hG (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩) ht ht.1
  have hG0 : G 0 = 0 := by simp [G, h0]
  rw [hG0] at hle
  have hf : F t ≤ 0 := by
    change Real.exp (-C*t) * F t ≤ 0 at hle
    nlinarith only [hle, Real.exp_pos (-C*t)]
  exact le_antisymm hf (hn t ht)

theorem difference_zero
    {e de v U : ℝ → Space → Vect} {q : ℝ → Space → ℝ}
    {E dE : ℝ → Fin 3 → L2Space} {ν B T : ℝ}
    (hT : 0 ≤ T) (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (he : ∀ t ∈ Icc 0 T, SliceH2 (e t))
    (hv : ∀ t ∈ Icc 0 T, ∀ i, ContDiff ℝ 1 (fun x => v t x i))
    (hvp : ∀ t ∈ Icc 0 T, ∀ i, periodic (fun x => v t x i))
    (hU : ∀ t ∈ Icc 0 T, ∀ i, ContDiff ℝ 1 (fun x => U t x i))
    (hq : ∀ t ∈ Icc 0 T, PressureH1 (q t))
    (hvb : ∀ t ∈ Icc 0 T, ∀ x i, |v t x i| ≤ B)
    (hDvb : ∀ t ∈ Icc 0 T, ∀ x i, |D i (fun y => v t y i) x| ≤ B)
    (hDUb : ∀ t ∈ Icc 0 T, ∀ x i k, |D k (fun y => U t y i) x| ≤ B)
    (hvdiv : ∀ t ∈ Icc 0 T, ∀ x, div (v t) x = 0)
    (hediv : ∀ t ∈ Icc 0 T, ∀ x, div (e t) x = 0)
    (hpde : ∀ t ∈ Icc 0 T, ∀ x i,
      de t x i + (∑ k, v t x k * D k (fun y => e t y i) x) +
        (∑ k, e t x k * D k (fun y => U t y i) x) =
        -D i (q t) x + ν * lap (fun y => e t y i) x)
    (hc : ∀ i, ContinuousOn (fun t => E t i) (Icc 0 T))
    (hE : ∀ t ∈ Icc 0 T, ∀ i, (fun x => E t i x) =ᵐ[measure] (fun x => e t x i))
    (hdE : ∀ t ∈ Icc 0 T, ∀ i, (fun x => dE t i x) =ᵐ[measure] (fun x => de t x i))
    (hder : ∀ t ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun t => E t i) (dE t i) (Icc 0 T) t)
    (h0 : ∀ x, e 0 x = 0) : ∀ t ∈ Icc 0 T, ∀ x, e t x = 0 := by
  have hderF (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun t => energy (e t)) (2 * work (e t) (de t)) t :=
    (energy_hasDerivWithinAt (s := Icc 0 T) (t := t) ⟨ht.1.le, ht.2.le⟩ hE (hdE t ⟨ht.1.le, ht.2.le⟩)
      (hder t ⟨ht.1.le, ht.2.le⟩)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hb (t : ℝ) (ht : t ∈ Ioo 0 T) : 2 * work (e t) (de t) ≤ (6*B) * energy (e t) := by
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hde (i : Fin 3) : MemLp (fun x => de t x i) 2 measure :=
      (memLp_congr_ae (hdE t ht' i)).mp (Lp.memLp (dE t i))
    have hh := difference_energy_inequality hν hB (he t ht') hde (hv t ht') (hvp t ht')
      (hU t ht') (hq t ht') (hvb t ht') (hDvb t ht') (hDUb t ht') (hvdiv t ht')
      (hediv t ht') (hpde t ht')
    nlinarith only [hh]
  have hz := energy_gronwall_zero hT (continuousOn_energy hc hE) hderF hb
    (show energy (e 0) = 0 by simp [energy, h0]) (fun t _ => energy_nonneg (e t))
  intro t ht
  exact eq_zero_of_energy_zero (fun i => ((he t ht).smooth i).continuous) (he t ht).per
    (he t ht).square_integrable (hz t ht)

theorem lap_sub {f g : Space → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : Space) : lap (fun y => f y - g y) x = lap f x - lap g x := by
  have hd : ∀ i, D i (fun y => f y - g y) = fun y => D i f y - D i g y :=
    fun i => funext (D_sub (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)) i)
  simp only [lap, hd, D_sub ((contDiff_D hf _).differentiable (by norm_num))
    ((contDiff_D hg _).differentiable (by norm_num)), Finset.sum_sub_distrib]

theorem SliceH2.sub {v U : Space → Vect} (hv : SliceH2 v) (hU : SliceH2 U) :
    SliceH2 (fun x i => v x i - U x i) := by
  have hd (i k : Fin 3) : D k (fun x => v x i - U x i) =
      fun x => D k (fun y => v y i) x - D k (fun y => U y i) x :=
    funext (D_sub ((hv.smooth i).differentiable (by norm_num))
      ((hU.smooth i).differentiable (by norm_num)) k)
  refine ⟨fun i => (hv.smooth i).sub (hU.smooth i),
    fun i => periodic_sub (hv.per i) (hU.per i),
    fun i => (hv.square_integrable i).sub (hU.square_integrable i), ?_, ?_⟩
  · intro i k
    rw [hd]
    exact (hv.derivative_square_integrable i k).sub (hU.derivative_square_integrable i k)
  · intro i k l
    rw [hd]
    change MemLp (fun x => D l (fun y => D k (fun z => v z i) y - D k (fun z => U z i) y) x) 2 measure
    simp_rw [D_sub ((contDiff_D (hv.smooth i) k).differentiable (by norm_num))
      ((contDiff_D (hU.smooth i) k).differentiable (by norm_num))]
    exact (hv.second_square_integrable i k l).sub (hU.second_square_integrable i k l)

theorem PressureH1.sub {p q : Space → ℝ} (hp : PressureH1 p) (hq : PressureH1 q) :
    PressureH1 (fun x => p x - q x) := by
  refine ⟨hp.smooth.sub hq.smooth, periodic_sub hp.per hq.per,
    hp.square_integrable.sub hq.square_integrable, ?_⟩
  intro k
  change MemLp (fun x => D k (fun y => p y - q y) x) 2 measure
  simp_rw [D_sub (hp.smooth.differentiable (by norm_num))
    (hq.smooth.differentiable (by norm_num))]
  exact (hp.derivative_square_integrable k).sub (hq.derivative_square_integrable k)

theorem measure_univ : measure univ = ⊤ := by
  rw [measure, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply_univ, Real.volume_Ioc]
  have hvol : (volume : Measure (Coord 2)) univ = ⊤ := by
    rw [volume_pi, Measure.pi_univ, Fin.prod_univ_two, Real.volume_univ]
    simp
  rw [hvol]
  norm_num

theorem fderiv_eq_zero_of_D_eq_zero {q : Space → ℝ} {x : Space}
    (hq : ∀ i, D i q x = 0) : fderiv ℝ q x = 0 := by
  apply ContinuousLinearMap.ext
  intro y
  have hy : y = y.1 0 • frame 0 + y.1 1 • frame 1 + y.2 • frame 2 := by
    ext i
    · fin_cases i <;> simp [frame]
    · simp [frame]
  change fderiv ℝ q x y = 0
  rw [hy]
  dsimp only [D] at hq
  simp only [map_add, map_smul, hq, smul_zero, add_zero]

theorem pressure_zero_of_gradient_zero {q : Space → ℝ}
    (hq : Differentiable ℝ q) (h2 : MemLp q 2 measure)
    (hD : ∀ x i, D i q x = 0) : ∀ x, q x = 0 := by
  have hconst : q = fun _ => q 0 := funext fun x =>
    is_const_of_fderiv_eq_zero hq (fun x => fderiv_eq_zero_of_D_eq_zero (hD x)) x 0
  rw [hconst] at h2
  have h0 : q 0 = 0 := by
    rcases (memLp_const_iff (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤)).mp h2 with h | h
    · exact h
    · simp only [measure_univ, lt_self_iff_false] at h
  intro x
  rw [hconst, h0]

theorem unique_velocity_and_pressure
    {u du v dv f : ℝ → Space → Vect} {p q : ℝ → Space → ℝ} {T ν : ℝ}
    (hT : 0 < T) (hν : 0 ≤ ν)
    (hu : EnergyRegularOn u du p T) (hv : EnergyRegularOn v dv q T)
    (hupde : solvesOn ν f u du p T) (hvpde : solvesOn ν f v dv q T)
    (h0 : ∀ x, v 0 x = u 0 x) :
    (∀ t ∈ Icc 0 T, ∀ x, v t x = u t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x, q t x = p t x) := by
  rcases hu.strong_time with ⟨U, dU, hUc, hUr, hdUr, hUd⟩
  rcases hv.strong_time with ⟨V, dV, hVc, hVr, hdVr, hVd⟩
  rcases hu.bounded with ⟨BU, hBU, hUb, hDUb⟩
  rcases hv.bounded with ⟨BV, hBV, hVb, hDVb⟩
  let e : ℝ → Space → Vect := fun t x i => v t x i - u t x i
  let de : ℝ → Space → Vect := fun t x i => dv t x i - du t x i
  let r : ℝ → Space → ℝ := fun t x => q t x - p t x
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (i k : Fin 3) :
      D k (fun y => e t y i) x =
        D k (fun y => v t y i) x - D k (fun y => u t y i) x :=
    D_sub ((hv.space t ht).smooth i |>.differentiable (by norm_num))
      ((hu.space t ht).smooth i |>.differentiable (by norm_num)) k x
  have hediv (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : div (e t) x = 0 := by
    simp only [div, hd t ht, Finset.sum_sub_distrib]
    change div (v t) x - div (u t) x = 0
    rw [hvpde.1 t ht, hupde.1 t ht, sub_self]
  have hePDE (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (i : Fin 3) :
      de t x i + (∑ k, v t x k * D k (fun y => e t y i) x) +
        (∑ k, e t x k * D k (fun y => u t y i) x) =
        -D i (r t) x + ν * lap (fun y => e t y i) x := by
    have huv := hupde.2 t ht x i
    have hvv := hvpde.2 t ht x i
    simp only [hd t ht]
    change dv t x i - du t x i +
      (∑ k, v t x k * (D k (fun y => v t y i) x - D k (fun y => u t y i) x)) +
      (∑ k, (v t x k - u t x k) * D k (fun y => u t y i) x) =
      -D i (fun y => q t y - p t y) x + ν * lap (fun y => v t y i - u t y i) x
    rw [lap_sub ((hv.space t ht).smooth i) ((hu.space t ht).smooth i),
      D_sub ((hv.pressure t ht).smooth.differentiable (by norm_num))
        ((hu.pressure t ht).smooth.differentiable (by norm_num))]
    simp only [Fin.sum_univ_three] at huv hvv ⊢
    linear_combination hvv - huv
  have he : ∀ t ∈ Icc 0 T, ∀ x, e t x = 0 := by
    apply difference_zero (E := fun t i => V t i - U t i)
      (dE := fun t i => dV t i - dU t i) (B := BV + BU) hT.le hν (add_nonneg hBV hBU)
      (fun t ht => (hv.space t ht).sub (hu.space t ht))
      (fun t ht i => ((hv.space t ht).smooth i).of_le (by norm_num))
      (fun t ht => (hv.space t ht).per)
      (fun t ht i => ((hu.space t ht).smooth i).of_le (by norm_num))
      (fun t ht => (hv.pressure t ht).sub (hu.pressure t ht))
      (fun t ht x i => (hVb t ht x i).trans (le_add_of_nonneg_right hBU))
      (fun t ht x i => (hDVb t ht x i i).trans (le_add_of_nonneg_right hBU))
      (fun t ht x i k => (hDUb t ht x i k).trans (le_add_of_nonneg_left hBV))
      hvpde.1 hediv hePDE (fun i => (hVc i).sub (hUc i))
    · intro t ht i
      filter_upwards [Lp.coeFn_sub (V t i) (U t i), hVr t ht i, hUr t ht i] with x hx hvx hux
      simpa only [Pi.sub_apply, e, hvx, hux] using hx
    · intro t ht i
      filter_upwards [Lp.coeFn_sub (dV t i) (dU t i), hdVr t ht i, hdUr t ht i] with x hx hvx hux
      simpa only [Pi.sub_apply, de, hvx, hux] using hx
    · intro t ht i
      exact (hVd t ht i).sub (hUd t ht i)
    · intro x
      ext i
      simp [h0 x]
  have hvel (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) : v t x = u t x := by
    ext i
    exact sub_eq_zero.mp (congrFun (he t ht x) i)
  refine ⟨hvel, ?_⟩
  intro t ht
  have hslice : v t = u t := funext (hvel t ht)
  have htime (x : Space) (i : Fin 3) : dv t x i = du t x i := by
    have hh := (hu.pointwise_time t ht x i).congr
      (fun s hs => congrFun (hvel s hs x) i) (congrFun (hvel t ht x) i)
    exact ((hv.pointwise_time t ht x i).derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
      (hh.derivWithin (uniqueDiffOn_Icc hT t ht))
  have hgrad (x : Space) (i : Fin 3) : D i (fun y => q t y - p t y) x = 0 := by
    have h1 := hupde.2 t ht x i
    have h2 := hvpde.2 t ht x i
    rw [htime, hslice] at h2
    rw [D_sub ((hv.pressure t ht).smooth.differentiable (by norm_num))
      ((hu.pressure t ht).smooth.differentiable (by norm_num))]
    linarith only [h1, h2]
  have hpq := (hv.pressure t ht).sub (hu.pressure t ht)
  have hh := pressure_zero_of_gradient_zero (hpq.smooth.differentiable (by norm_num))
    hpq.square_integrable hgrad
  intro x
  exact sub_eq_zero.mp (hh x)

theorem ComparisonClass.energyRegularOn
    {u : ℝ → Space → Vect} {p : ℝ → Space → ℝ}
    (h : ComparisonClass u p) {T : ℝ} (hT : 0 < T) : EnergyRegularOn u (dt u) p T := by
  rcases h.velocity_C1L2 T hT with ⟨U, dU, hc, _, hr, hdr, hd⟩
  exact ⟨(h.velocity_H2 T hT).1, (h.pressure_H1 T hT).1,
    fun t ht x i => (h.time_derivative t ht.1 x i).mono Icc_subset_Ici_self,
    ⟨U, dU, hc, hr, hdr, hd⟩, h.bounds T hT⟩

theorem comparison_unique
    {ν : ℝ} {f u v : ℝ → Space → Vect} {p q : ℝ → Space → ℝ}
    (hν : 0 ≤ ν) (hu : ComparisonClass u p) (hv : ComparisonClass v q)
    (H : navierStokes ν f u p) (G : navierStokes ν f v q) :
    ∀ t ≥ 0, (∀ x, v t x = u t x) ∧ (∀ x, q t x = p t x) := by
  intro t ht
  have hT : 0 < t + 1 := by linarith only [ht]
  have huP : solvesOn ν f u (dt u) p (t + 1) :=
    ⟨fun s hs => H.1 s hs.1, fun s hs => H.2.1 s hs.1⟩
  have hvP : solvesOn ν f v (dt v) q (t + 1) :=
    ⟨fun s hs => G.1 s hs.1, fun s hs => G.2.1 s hs.1⟩
  have hh := unique_velocity_and_pressure hT hν (hu.energyRegularOn hT)
    (hv.energyRegularOn hT) huP hvP (fun x => (G.2.2 x).trans (H.2.2 x).symm)
  have hmem : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
  exact ⟨hh.1 t hmem, hh.2 t hmem⟩

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CylinderUniqueness
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Cylinder
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem split_update (y : Coord 3) (i : Fin 3) (s : ℝ) :
    split (Function.update y i s) = split y + (s - y i) • frame i := by
  fin_cases i
  all_goals
    ext j
    · fin_cases j <;> simp [split, horizontal, frame]
    · simp [split, horizontal, frame]

theorem spatialD_flatten {F : ℝ → Space → ℝ} {t : ℝ}
    (hf : Differentiable ℝ (F t)) (i : Fin 3) (y : Coord 3) :
    spatialD i (fun s z => F s (split z)) t y = D i (F t) (split y) := by
  have ha : HasDerivAt (fun s : ℝ => split y + (s - y i) • frame i) (frame i) (y i) := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id (y i)).sub_const (y i)).smul_const (frame i)).const_add (split y)
  have hp : HasFDerivAt (F t) (fderiv ℝ (F t) (split y))
      (split y + (y i - y i) • frame i) := by
    simpa only [sub_self, zero_smul, add_zero] using (hf (split y)).hasFDerivAt
  have hh := hp.comp_hasDerivAt (y i) ha
  simpa only [spatialD, split_update, D, Function.comp_def] using hh.deriv

theorem second_spatialD_flatten {F : ℝ → Space → ℝ} {t : ℝ}
    (hf : ContDiff ℝ 2 (F t)) (i k : Fin 3) (y : Coord 3) :
    spatialD i (spatialD k (fun s z => F s (split z))) t y =
      D i (D k (F t)) (split y) := by
  change deriv (fun s => spatialD k (fun r z => F r (split z)) t (Function.update y i s)) (y i) = _
  simp_rw [spatialD_flatten (hf.differentiable (by norm_num))]
  exact spatialD_flatten (F := fun _ => D k (F t)) (t := t) ((contDiff_D hf k).differentiable (by norm_num)) i y

theorem laplacian_flatten {F : ℝ → Space → ℝ} {t : ℝ}
    (hf : ContDiff ℝ 2 (F t)) (y : Coord 3) :
    laplacian (fun s z => F s (split z)) t y = lap (F t) (split y) := by
  simp only [laplacian, lap, second_spatialD_flatten hf]

theorem navierStokes_flatten_iff
    {ν : ℝ} {f u : ℝ → Space → Vect} {p : ℝ → Space → ℝ}
    (hu : ∀ t ≥ 0, ∀ i, ContDiff ℝ 2 (fun x => u t x i))
    (hp : ∀ t ≥ 0, Differentiable ℝ (p t)) :
    NavierStokes ν (fun t y => u t (split y)) (fun t y => p t (split y))
      (fun t y => f t (split y)) ↔ navierStokes ν f u p := by
  have hdiv (t : ℝ) (ht : 0 ≤ t) (y : Coord 3) :
      divergence (fun s z => u s (split z)) t y = div (u t) (split y) := by
    unfold divergence div
    apply Finset.sum_congr rfl
    intro i _
    exact spatialD_flatten (F := fun s x => u s x i) (t := t) ((hu t ht i).differentiable (by norm_num)) i y
  have hadv (t : ℝ) (ht : 0 ≤ t) (y : Coord 3) (i : Fin 3) :
      advection (fun s z => u s (split z)) (fun s z => u s (split z) i) t y =
        ∑ k, u t (split y) k * D k (fun x => u t x i) (split y) := by
    unfold advection
    simp_rw [spatialD_flatten (F := fun s x => u s x i) (t := t) ((hu t ht i).differentiable (by norm_num))]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro t ht x
      simpa only [hdiv t ht, split_join] using h.2.1 t ht (join x)
    · intro t ht x i
      have hh := h.1 t ht (join x) i
      simpa only [hadv t ht, spatialD_flatten (hp t ht), laplacian_flatten (F := fun s x => u s x i) (t := t) (hu t ht i),
        timeD, dt, split_join] using hh
    · intro x
      simpa only [split_join] using h.2.2 (join x)
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro t ht y i
      simpa only [hadv t ht, spatialD_flatten (hp t ht), laplacian_flatten (F := fun s x => u s x i) (t := t) (hu t ht i),
        timeD, dt] using h.2.1 t ht (split y) i
    · intro t ht y
      simpa only [hdiv t ht] using h.1 t ht (split y)
    · intro y
      exact h.2.2 (split y)

theorem comparison_unique_coordinates
    {ν : ℝ} {f u v : VectorField 3} {p q : ScalarField 3}
    (hν : 0 ≤ ν)
    (hu : ComparisonClass (fun t x => u t (join x)) (fun t x => p t (join x)))
    (hv : ComparisonClass (fun t x => v t (join x)) (fun t x => q t (join x)))
    (H : NavierStokes ν u p f) (G : NavierStokes ν v q f) :
    ∀ t ≥ 0, (∀ x, v t x = u t x) ∧ (∀ x, q t x = p t x) := by
  have hU (t : ℝ) (ht : 0 ≤ t) : SliceH2 (fun x => u t (join x)) :=
    (hu.velocity_H2 (t+1) (by linarith only [ht])).1 t ⟨ht, by linarith⟩
  have hV (t : ℝ) (ht : 0 ≤ t) : SliceH2 (fun x => v t (join x)) :=
    (hv.velocity_H2 (t+1) (by linarith only [ht])).1 t ⟨ht, by linarith⟩
  have hP (t : ℝ) (ht : 0 ≤ t) : PressureH1 (fun x => p t (join x)) :=
    (hu.pressure_H1 (t+1) (by linarith only [ht])).1 t ⟨ht, by linarith⟩
  have hQ (t : ℝ) (ht : 0 ≤ t) : PressureH1 (fun x => q t (join x)) :=
    (hv.pressure_H1 (t+1) (by linarith only [ht])).1 t ⟨ht, by linarith⟩
  have HU : navierStokes ν (fun t x => f t (join x)) (fun t x => u t (join x))
      (fun t x => p t (join x)) :=
    (navierStokes_flatten_iff (fun t ht => (hU t ht).smooth)
      (fun t ht => (hP t ht).smooth.differentiable (by norm_num))).mp (by simpa only [join_split] using H)
  have HV : navierStokes ν (fun t x => f t (join x)) (fun t x => v t (join x))
      (fun t x => q t (join x)) :=
    (navierStokes_flatten_iff (fun t ht => (hV t ht).smooth)
      (fun t ht => (hQ t ht).smooth.differentiable (by norm_num))).mp (by simpa only [join_split] using G)
  intro t ht
  have hh := comparison_unique hν hu hv HU HV t ht
  exact ⟨fun y => by simpa only [join_split] using hh.1 (split y),
    fun y => by simpa only [join_split] using hh.2 (split y)⟩

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CylinderMeasure
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Cylinder
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem coeFn_liftL2 (f : Lp ℝ 2 (volume : Measure (Coord 2))) :
    (fun x => liftL2 f x) =ᵐ[measure] (fun x => f x.1) :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_horizontal

theorem liftL2_rep {f : Coord 2 → ℝ} {F : Lp ℝ 2 (volume : Measure (Coord 2))}
    (hF : (fun X => F X) =ᵐ[volume] f) :
    (fun x => liftL2 F x) =ᵐ[measure] (fun x => f x.1) :=
  (coeFn_liftL2 F).trans (measurePreserving_horizontal.quasiMeasurePreserving.ae_eq_comp hF)

theorem memLp_lift {f : Coord 2 → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun x : Space => f x.1) 2 measure :=
  hf.comp_measurePreserving measurePreserving_horizontal

theorem coeFn_tailsToL2 (f : TailSpace.compatible 2) :
    (fun x => tailsToL2 f x) =ᵐ[measure] (fun x => f.val.1 x.1) :=
  liftL2_rep (TailSpace.coeFn_toL2 f)

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailDifferentiability
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem ContinuousTails.memLp {f : ScalarField 2} (hf : ContinuousTails f) (t : ℝ) :
    MemLp (f t) 2 volume := by
  obtain ⟨F, -, hr⟩ := hf
  simpa only [hr] using member_memLp (F t)

theorem ContinuousTails.cylinderL2 {f : ScalarField 2} (hf : ContinuousTails f) (T : ℝ) :
    Cylinder.continuousL2On (fun t x => f t x.1) T := by
  obtain ⟨F, hF, hr⟩ := hf
  refine ⟨fun t => Cylinder.tailsToL2 (F t),
    Cylinder.tailsToL2.continuous.comp_continuousOn (hF.mono Icc_subset_Ici_self), ?_⟩
  intro t _
  simpa only [hr] using Cylinder.coeFn_tailsToL2 (F t)

theorem ContinuousTails.bounded {f : ScalarField 2} (hf : ContinuousTails f)
    {T : ℝ} (hT : 0 ≤ T) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ X, |f t X| ≤ B := by
  obtain ⟨F, hF, hr⟩ := hf
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (f := fun t => ‖F t‖) (nonempty_Icc.mpr hT)
    (ContinuousOn.norm (E := compatible 2) (hF.mono Icc_subset_Ici_self))
  refine ⟨‖F s‖, norm_nonneg (F s), fun t ht X => ?_⟩
  calc
    |f t X| = ‖(F t).val.1 X‖ := by rw [hr]; rfl
    _ ≤ ‖(F t).val.1‖ := BoundedContinuousFunction.norm_coe_le_norm (F t).val.1.toBCF X
    _ ≤ ‖F t‖ := norm_fst_le (F t).val
    _ ≤ ‖F s‖ := hmax ht

theorem C1Tails.continuous {f : ScalarField 2} (hf : C1Tails f) : ContinuousTails f := by
  obtain ⟨F, dF, hF, -, hr, -⟩ := hf
  exact ⟨F, hF, hr⟩

theorem hasDerivWithinAt_eval {F dF : ℝ → compatible 2} {t : ℝ}
    (hF : HasDerivWithinAt F (dF t) (Ici 0) t) (X : Coord 2) :
    HasDerivWithinAt (fun s => (F s).val.1 X) ((dF t).val.1 X) (Ici 0) t := by
  have hh : HasFDerivAt (eval X) (eval X) (F t) := (eval X).hasFDerivAt (x := F t)
  exact HasFDerivAt.comp_hasDerivWithinAt (F := compatible 2) (E := ℝ) t hh hF

theorem C1Tails.cylinderC1 {f : ScalarField 2} (hf : C1Tails f) (T : ℝ) :
    ∃ G dG : ℝ → Cylinder.L2Space,
      ContinuousOn G (Icc 0 T) ∧ ContinuousOn dG (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, (fun x => G t x) =ᵐ[Cylinder.measure] (fun x => f t x.1)) ∧
      (∀ t ∈ Icc 0 T, (fun x => dG t x) =ᵐ[Cylinder.measure] (fun x => timeD f t x.1)) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt G (dG t) (Icc 0 T) t) := by
  obtain ⟨F, dF, hF, hdF, hr, hder⟩ := hf
  refine ⟨fun t => Cylinder.tailsToL2 (F t), fun t => Cylinder.tailsToL2 (dF t),
    Cylinder.tailsToL2.continuous.comp_continuousOn (hF.mono Icc_subset_Ici_self),
    Cylinder.tailsToL2.continuous.comp_continuousOn (hdF.mono Icc_subset_Ici_self), ?_, ?_, ?_⟩
  · intro t ht
    simpa only [hr] using Cylinder.coeFn_tailsToL2 (F t)
  · intro t ht
    have hr' (X : Coord 2) : (dF t).val.1 X = timeD f t X := by
      have hd : HasDerivWithinAt (fun s => f s X) ((dF t).val.1 X) (Ici 0) t := by
        simpa only [hr] using hasDerivWithinAt_eval (hder t ht.1) X
      exact (hd.derivWithin (uniqueDiffOn_Ici 0 t ht.1)).symm
    simpa only [hr'] using Cylinder.coeFn_tailsToL2 (dF t)
  · intro t ht
    have hh : HasFDerivAt Cylinder.tailsToL2 Cylinder.tailsToL2 (F t) :=
      Cylinder.tailsToL2.hasFDerivAt (x := F t)
    exact (HasFDerivAt.comp_hasDerivWithinAt (F := compatible 2) (E := Cylinder.L2Space)
      t hh (hder t ht.1)).mono Icc_subset_Ici_self

theorem continuousTails_zero : ContinuousTails (fun _ _ => 0) :=
  ⟨fun _ => 0, continuousOn_const, fun _ _ => rfl⟩

end VelocityDetection.TailSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CompactTails
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem hasDerivAt_intersection {F dF : ℝ → compatible 2}
    (hdF : Continuous dF)
    (hder : ∀ t X, HasDerivAt (fun s => (F s).val.1 X) ((dF t).val.1 X) t) (t : ℝ) :
    HasDerivAt F (dF t) t := by
  have heq (s : ℝ) : F s = F 0 + ∫ r in (0 : ℝ)..s, dF r := by
    apply ext_fun
    intro X
    change (F s).val.1 X = eval X (F 0 + ∫ r in (0 : ℝ)..s, dF r)
    rw [map_add]
    have hint : (∫ r in (0 : ℝ)..s, eval X (dF r)) = eval X (∫ r in (0 : ℝ)..s, dF r) :=
      ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ) (μ := volume) (E := compatible 2) (F := ℝ)
        (eval X) (Continuous.intervalIntegrable (E := compatible 2) hdF 0 s)
    rw [← hint]
    have hc : Continuous (fun r => (dF r).val.1 X) := (eval X).continuous.comp hdF
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r (_ : r ∈ uIcc (0 : ℝ) s) => hder r X) (hc.intervalIntegrable 0 s)
    simp only [eval_apply]
    rw [hh]
    ring
  have hm : StronglyMeasurable dF := Continuous.stronglyMeasurable hdF
  have H := HasDerivAt.const_add (F := compatible 2) (F 0)
    (intervalIntegral.integral_hasDerivAt_right (E := compatible 2)
      (Continuous.intervalIntegrable (E := compatible 2) hdF 0 t)
      hm.stronglyMeasurableAtFilter hdF.continuousAt)
  exact HasDerivAt.congr_of_eventuallyEq (F := compatible 2) H (Filter.Eventually.of_forall heq)

theorem c1Tails_of_smooth_support {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hs : LocalHorizontalSupport f) : C1Tails f := by
  let g : ScalarField 2 := fun t X => JointCalculus.dAlong (1, 0) (uncurry f) (t, X)
  have hg : ContDiff ℝ ∞ (uncurry g) := JointCalculus.contDiff_dAlong _ hf
  have hgs : LocalHorizontalSupport g := hs.dAlong _
  let F : ℝ → compatible 2 := fun t => ofCompact (f t)
    (hf.continuous.comp (continuous_const.prodMk continuous_id)) (hs.slice t)
  let dF : ℝ → compatible 2 := fun t => ofCompact (g t)
    (hg.continuous.comp (continuous_const.prodMk continuous_id)) (hgs.slice t)
  have hdF : Continuous dF := continuous_ofCompact_curve hg.continuous hgs
  refine ⟨F, dF, (continuous_ofCompact_curve hf.continuous hs).continuousOn,
    hdF.continuousOn, fun _ _ => rfl, ?_⟩
  intro t ht
  apply HasDerivAt.hasDerivWithinAt (𝕜 := ℝ) (F := compatible 2) (hasDerivAt_intersection hdF ?_ t)
  intro s X
  change HasDerivAt (fun r => f r X) (JointCalculus.dAlong (1, 0) (uncurry f) (s, X)) s
  simpa only [comp_def, JointCalculus.dAlong, uncurry_apply_pair, id_eq] using
    ((hf.differentiable (by simp) (s, X)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s X)))

theorem spatial_c1Tails_of_smooth_support {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hs : LocalHorizontalSupport f) (i : Fin 2) :
    C1Tails (spatialD i f) := by
  have hdiff : ContDiff ℝ ∞ (uncurry (spatialD i f)) := by
    have heq : uncurry (spatialD i f) = JointCalculus.dAlong (0, Pi.single i 1) (uncurry f) :=
      funext fun q => JointCalculus.spatialD_eq hf i q.1 q.2
    rw [heq]
    exact JointCalculus.contDiff_dAlong _ hf
  exact c1Tails_of_smooth_support hdiff (hs.spatialD hf i)

theorem second_continuousTails_of_smooth_support {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hs : LocalHorizontalSupport f) (i k : Fin 2) :
    ContinuousTails (spatialD k (spatialD i f)) := by
  have hdiff : ContDiff ℝ ∞ (uncurry (spatialD i f)) := by
    have heq : uncurry (spatialD i f) = JointCalculus.dAlong (0, Pi.single i 1) (uncurry f) :=
      funext fun q => JointCalculus.spatialD_eq hf i q.1 q.2
    rw [heq]
    exact JointCalculus.contDiff_dAlong _ hf
  exact (spatial_c1Tails_of_smooth_support hdiff (hs.spatialD hf i) k).continuous

end VelocityDetection.TailSpace
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_CylinderDLift
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.Cylinder
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty

theorem D_lift {f : Coord 2 → ℝ} (hf : Differentiable ℝ f) (i : Fin 3) (x : Space) :
    D i (fun y : Space => f y.1) x = fderiv ℝ f x.1 (frame i).1 := by
  have hh := ((hf x.1).hasFDerivAt.comp x (hasFDerivAt_fst (p := x))).fderiv
  change fderiv ℝ (fun y : Space => f y.1) x = _ at hh
  simp only [D, hh, ContinuousLinearMap.comp_apply]
  rfl

theorem D_lift_eq {f : ScalarField 2} {t : ℝ}
    (hf : Differentiable ℝ (f t)) (i : Fin 3) (x : Space) :
    D i (fun y : Space => f t y.1) x = horizontalD i f t x.1 := by
  rw [D_lift hf]
  fin_cases i
  · change fderiv ℝ (f t) x.1 (frame 0).1 = spatialD 0 f t x.1
    rw [spatialD_eq_fderiv 0 t x.1 (hf x.1)]
    congr 1
    ext j
    fin_cases j <;> simp [frame]
  · change fderiv ℝ (f t) x.1 (frame 1).1 = spatialD 1 f t x.1
    rw [spatialD_eq_fderiv 1 t x.1 (hf x.1)]
    congr 1
    ext j
    fin_cases j <;> simp [frame]
  · simp [frame, horizontalD]

theorem slice_smooth {f : ScalarField 2} (hf : ContDiff ℝ ∞ (uncurry f)) (t : ℝ) :
    ContDiff ℝ ∞ (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun X : Coord 2 => (t, X)))

theorem second_D_lift_eq {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (i k : Fin 3) (t : ℝ) (x : Space) :
    D k (D i (fun y : Space => f t y.1)) x = horizontalD k (horizontalD i f) t x.1 := by
  have hh : D i (fun y : Space => f t y.1) = fun y => horizontalD i f t y.1 :=
    funext (D_lift_eq ((slice_smooth hf t).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) i)
  rw [hh]
  exact D_lift_eq ((slice_smooth (contDiff_horizontalD hf i) t).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) k x

theorem horizontalD_tails {f : ScalarField 2}
    (hf : ∀ i, TailSpace.ContinuousTails (spatialD i f)) (i : Fin 3) :
    TailSpace.ContinuousTails (horizontalD i f) := by
  fin_cases i
  · exact hf 0
  · exact hf 1
  · exact TailSpace.continuousTails_zero

theorem second_horizontalD_tails {f : ScalarField 2}
    (hf : ∀ i k, TailSpace.ContinuousTails (spatialD k (spatialD i f))) (i k : Fin 3) :
    TailSpace.ContinuousTails (horizontalD k (horizontalD i f)) := by
  fin_cases i
  · exact horizontalD_tails (hf 0) k
  · exact horizontalD_tails (hf 1) k
  · have hh : horizontalD k (horizontalD 2 f) = fun _ _ => 0 := by
      funext t X
      fin_cases k <;> simp [horizontalD, spatialD]
    change TailSpace.ContinuousTails (horizontalD k (horizontalD (2 : Fin 3) f))
    rw [hh]
    exact TailSpace.continuousTails_zero

theorem comparisonClass_lift_of_tails (v : ℝ → Coord 2 → Vect)
    (hs : ∀ i, ContDiff ℝ ∞ (uncurry (fun t X => v t X i)))
    (hv : ∀ i, TailSpace.C1Tails (fun t X => v t X i))
    (hD : ∀ i k, TailSpace.ContinuousTails (spatialD k (fun t X => v t X i)))
    (hDD : ∀ i k l, TailSpace.ContinuousTails (spatialD l (spatialD k (fun t X => v t X i)))) :
    ComparisonClass (fun t x => v t x.1) (fun _ _ => 0) := by
  have hs' (t : ℝ) (i : Fin 3) : Differentiable ℝ (fun X => v t X i) :=
    (slice_smooth (hs i) t).differentiable (by simp)
  have hd (i k : Fin 3) := horizontalD_tails (hD i) k
  have hdd (i k l : Fin 3) := second_horizontalD_tails (hDD i) k l
  have Df (i k : Fin 3) (t : ℝ) : D k (fun x : Space => v t x.1 i) =
      fun x => horizontalD k (fun t X => v t X i) t x.1 :=
    funext (D_lift_eq (f := fun t X => v t X i) (hs' t i) k)
  have DDf (i k l : Fin 3) (t : ℝ) : D l (D k (fun x : Space => v t x.1 i)) =
      fun x => horizontalD l (horizontalD k (fun t X => v t X i)) t x.1 :=
    funext (second_D_lift_eq (hs i) k l t)
  have Dz (k : Fin 3) : D k (fun _ : Space => (0 : ℝ)) = fun _ => 0 := by
    funext x
    simp [D, fderiv_const_apply]
  have pull : Continuous (fun q : ℝ × Space => (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i
        have hi : ContDiff ℝ 2 (fun X => v t X i) := (slice_smooth (hs i) t).of_le (by decide)
        exact hi.comp contDiff_fst
      · intro i X z
        rfl
      · intro i
        exact memLp_lift ((hv i).continuous.memLp t)
      · intro i k
        simpa only [Df i k t] using memLp_lift ((hd i k).memLp t)
      · intro i k l
        simpa only [DDf] using memLp_lift ((hdd i k l).memLp t)
    · intro i
      exact (hv i).continuous.cylinderL2 T
    · intro i k
      simpa only [Df] using (hd i k).cylinderL2 T
    · intro i k l
      simpa only [DDf] using (hdd i k l).cylinderL2 T
  · intro T hT
    choose G dG hc hdc hr hdr hder using fun i => (hv i).cylinderC1 T
    refine ⟨fun t i => G i t, fun t i => dG i t, hc, hdc, ?_, ?_, ?_⟩
    · intro t ht i
      exact hr i t ht
    · intro t ht i
      exact hdr i t ht
    · intro t ht i
      exact hder i t ht
  · intro T hT
    have hz : continuousL2On (fun _ _ => 0) T :=
      ⟨fun _ => 0, continuousOn_const, fun t ht => Lp.coeFn_zero ..⟩
    refine ⟨?_, hz, ?_⟩
    · intro t ht
      refine ⟨contDiff_const, fun _ _ => rfl, MemLp.zero, ?_⟩
      intro k
      rw [Dz]
      exact MemLp.zero
    · intro i
      simpa only [Dz] using hz
  · intro t ht x i
    have hh : Differentiable ℝ (fun s => v s x.1 i) :=
      ((hs i).comp (contDiff_id.prodMk contDiff_const :
        ContDiff ℝ ∞ (fun s : ℝ => (s, x.1)))).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    exact (hh t).differentiableWithinAt.hasDerivWithinAt
  · intro T hT i
    exact ((hs i).continuous.comp pull).continuousOn
  · intro T hT i
    apply ((JointCalculus.contDiff_dAlong (1, 0) (hs i)).continuous.comp pull).continuousOn.congr
    intro q hq
    exact JointCalculus.timeD_eq (hs i) hq.1.1 q.2.1
  · intro T hT i k
    have hh := ((contDiff_horizontalD (hs i) k).continuous.comp pull).continuousOn (s := Icc 0 T ×ˢ univ)
    apply hh.congr
    intro q hq
    exact congrFun (Df i k q.1) q.2
  · intro T hT i k l
    have hh := ((contDiff_horizontalD (contDiff_horizontalD (hs i) k) l).continuous.comp pull).continuousOn (s := Icc 0 T ×ˢ univ)
    apply hh.congr
    intro q hq
    exact second_D_lift_eq (hs i) k l q.1 q.2
  · intro T hT
    exact continuousOn_const
  · intro T hT i
    simpa only [Dz] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ × Space => (0 : ℝ)) (Icc 0 T ×ˢ univ))
  · intro T hT
    choose B hB hb using fun i => (hv i).continuous.bounded hT.le
    choose C hC hc using fun i k => (hd i k).bounded hT.le
    have hc0 (i : Fin 3) : 0 ≤ ∑ k, C i k := Finset.sum_nonneg fun k _ => hC i k
    have htotal (i : Fin 3) : B i + ∑ k, C i k ≤ ∑ j, (B j + ∑ k, C j k) :=
      Finset.single_le_sum (fun j _ => add_nonneg (hB j) (hc0 j)) (Finset.mem_univ i)
    refine ⟨∑ i, (B i + ∑ k, C i k),
      Finset.sum_nonneg (fun i _ => add_nonneg (hB i) (hc0 i)), ?_, ?_⟩
    · intro t ht x i
      exact (hb i t ht x.1).trans ((le_add_of_nonneg_right (hc0 i)).trans (htotal i))
    · intro t ht x i k
      rw [Df i k t]
      have hk : C i k ≤ ∑ j, C i j := Finset.single_le_sum (fun j _ => hC i j) (Finset.mem_univ k)
      exact (hc i k t ht x.1).trans (hk.trans ((le_add_of_nonneg_left (hB i)).trans (htotal i)))

end VelocityDetection.Cylinder
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialCalculus
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SpatialCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open MeasureTheory

theorem contDiff_partialD {n : ℕ} (i : Fin n) {f : Coord n → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (partialD i f) := by
  have heq : partialD i f = fun X => fderiv ℝ f X (Pi.single i 1) :=
    funext (partialD_eq_fderiv i (hf.differentiable (by norm_num)))
  rw [heq]
  exact (hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).clm_apply contDiff_const

theorem partialD_mul {n : ℕ} (i : Fin n) {f g : Coord n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (X : Coord n) :
    partialD i (fun Y => f Y * g Y) X = partialD i f X * g X + f X * partialD i g X := by
  change partialD i (f * g) X = _
  simp only [partialD_eq_fderiv i (hf.mul hg), partialD_eq_fderiv i hf,
    partialD_eq_fderiv i hg]
  change fderiv ℝ (f * g) X (Pi.single i 1) = _
  rw [fderiv_mul (hf X) (hg X)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

end VelocityDetection.SpatialCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_HeatKernelsContDiffKernel
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.HeatKernels
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open ProbabilityTheory SpatialCalculus

theorem contDiff_kernel (ν t : ℝ) : ContDiff ℝ ∞ (kernel ν t) := by
  unfold kernel
  fun_prop

end VelocityDetection.HeatKernels
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_HeatKernelsNormalEqKernel
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.HeatKernels
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open SpatialCalculus

theorem normal_eq_kernel : normal 2 = kernel (1 / 2) 1 := by
  ext X
  rw [normal_two]
  simp only [kernel]
  congr 1 <;> congr 1 <;> ring

theorem contDiff_normal : ContDiff ℝ ∞ (normal 2) := by
  rw [normal_eq_kernel]
  exact contDiff_kernel _ _

theorem partialD_normal (i : Fin 2) (X : Coord 2) :
    partialD i (normal 2) X = -momentKernel i X := by
  rw [normal_eq_kernel, partialD_kernel]
  simp only [momentKernel, normal_eq_kernel]
  ring_nf

end VelocityDetection.HeatKernels
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SmoothProfiles
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SmoothProfiles
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff

theorem impulse_zero_of_time_nonpos (p : Coord 2) {t : ℝ} (ht : t ≤ 0) :
    impulse p t = 0 := by
  ext X
  simp [impulse, pulse_zero_of_nonpos ht]

end VelocityDetection.SmoothProfiles
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialCalculusPartialDComm
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SpatialCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff

theorem partialD_comm {n : ℕ} {f : Coord n → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Fin n) (X : Coord n) :
    partialD i (partialD j f) X = partialD j (partialD i f) X := by
  have heq (k : Fin n) : partialD k f = fun Y => fderiv ℝ f Y (Pi.single k 1) :=
    funext (partialD_eq_fderiv k (hf.differentiable (by norm_num)))
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiable (by norm_num)
  have hij (a b : Fin n) : partialD a (partialD b f) X =
      fderiv ℝ (fderiv ℝ f) X (Pi.single a 1) (Pi.single b 1) := by
    rw [partialD_eq_fderiv a ((contDiff_partialD b hf).differentiable (by norm_num)), heq b]
    rw [fderiv_clm_apply (hd X) (differentiableAt_const _)]
    simp
  rw [hij, hij]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq _ _

theorem partialD_neg {n : ℕ} (i : Fin n) (f : Coord n → ℝ) (X : Coord n) :
    partialD i (-f) X = -partialD i f X := by
  simp [partialD, spatialD]

theorem divergence_rotatedGradient {ψ : Coord 2 → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (X : Coord 2) :
    divergence (fun _ => rotatedGradient ψ) 0 X = 0 := by
  simp only [divergence, Fin.sum_univ_two, rotatedGradient, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  change partialD 0 (partialD 1 ψ) X + partialD 1 (-partialD 0 ψ) X = 0
  rw [partialD_neg, partialD_comm hψ 0 1]
  ring

end VelocityDetection.SpatialCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TranslationGates
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TranslationGates
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open SmoothProfiles SpatialCalculus

theorem divergence_field (R : ℝ) (c G X : Coord 2) :
    divergence (fun _ => field R c G) 0 X = 0 :=
  divergence_rotatedGradient (contDiff_infty.mp (contDiff_potential R c G) 2) X

end VelocityDetection.TranslationGates
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SpatialSlices
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
attribute [-simp] _root_.OAI.VelocityDetection.Cylinder.join_split _root_.OAI.VelocityDetection.HeatKernels.integral_kernel _root_.OAI.VelocityDetection.HeatKernels.integral_normal _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.TailSpace.Jets.glue_value _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_add _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.TailSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.heat_zero _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.norm_translate _root_.OAI.VelocityDetection.TailSpace.Jets.productL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_entry _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_add _root_.OAI.VelocityDetection.TailSpace.Jets.translate_entry _root_.OAI.VelocityDetection.TailSpace.Jets.translate_value _root_.OAI.VelocityDetection.TailSpace.Jets.translate_zero _root_.OAI.VelocityDetection.TailSpace.Jets.value_add _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.TailSpace.Jets.value_product _root_.OAI.VelocityDetection.TailSpace.Jets.value_smul _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.TailSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.TailSpace.eval_apply _root_.OAI.VelocityDetection.TailSpace.mul_apply _root_.OAI.VelocityDetection.TailSpace.norm_translate _root_.OAI.VelocityDetection.TailSpace.ofCompact_apply _root_.OAI.VelocityDetection.TailSpace.toC0_apply _root_.OAI.VelocityDetection.TailSpace.toL1_apply _root_.OAI.VelocityDetection.TailSpace.translate_add _root_.OAI.VelocityDetection.TailSpace.translate_apply _root_.OAI.VelocityDetection.TailSpace.translate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SpatialCalculus
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators

theorem contDiff_slice {n : ℕ} {v : VectorField n}
    (hv : ContDiff ℝ ∞ (fun q : ℝ × Coord n => v q.1 q.2)) (t : ℝ) :
    ContDiff ℝ ∞ (v t) :=
  hv.comp (show ContDiff ℝ ∞ (fun X : Coord n => (t, X)) from
    contDiff_const.prodMk contDiff_id)

theorem partialD_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Coord n → ℝ)
    (hf : ∀ k ∈ s, Differentiable ℝ (f k)) (i : Fin n) (X : Coord n) :
    partialD i (fun Y => ∑ k ∈ s, f k Y) X = ∑ k ∈ s, partialD i (f k) X := by
  rw [partialD_eq_fderiv i (by fun_prop (disch := aesop)), fderiv_fun_sum]
  · simp only [sum_apply]
    exact Finset.sum_congr rfl (fun k hk => (partialD_eq_fderiv i (hf k hk) X).symm)
  · exact fun k hk => hf k hk X

theorem divergence_congr_at {n : ℕ} {u v : VectorField n} (t : ℝ) (X : Coord n)
    (heq : u t = v t) : divergence u t X = divergence v t X := by
  simp only [divergence, spatialD, heq]

theorem divergence_sum {ι : Type*} (s : Finset ι) (v : ι → VectorField 2)
    (hv : ∀ k ∈ s, ∀ t, ContDiff ℝ ∞ (v k t)) (t : ℝ) (X : Coord 2) :
    divergence (fun t X => ∑ k ∈ s, v k t X) t X = ∑ k ∈ s, divergence (v k) t X := by
  simp only [divergence]
  have h (i : Fin 2) : spatialD i (fun t X => (∑ k ∈ s, v k t X) i) t X =
      ∑ k ∈ s, spatialD i (fun t X => v k t X i) t X := by
    simp only [Finset.sum_apply]
    exact partialD_sum s (fun k X => v k t X i)
      (fun k hk => ((contDiff_apply ℝ ℝ i).comp (hv k hk t)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) i X
  simp_rw [h]
  exact Finset.sum_comm

end VelocityDetection.SpatialCalculus
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_RoutingArray
attribute [-instance] _root_.OAI.VelocityDetection.TailSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.TailSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets _root_.OAI.VelocityDetection.TailSpace.instCompleteSpaceSubtypeProdZeroAtInftyContinuousMapCoordRealAEEqFunVolumeMemAddSubgroupLpOfNatENNRealSubmoduleCompatible
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.RoutingArray
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Expanding UniformDerivatives JointCalculus SmoothProfiles
variable (A : RoutingData) (ν : ℝ)

theorem divergence_stage (n : ℕ) (t : ℝ) (X : Coord 2) :
    divergence (stage A ν n) t X = 0 := by
  change divergence (fun t X => ∑ c : A.Instruction n,
    TranslationGates.field (radius ν A.K A.D n)
      (path A ν n c t) (deriv (path A ν n c) t) X) t X = 0
  rw [SpatialCalculus.divergence_sum]
  · apply Finset.sum_eq_zero
    intro c _
    exact TranslationGates.divergence_field (radius ν A.K A.D n)
      (path A ν n c t) (deriv (path A ν n c) t) X
  · intro c _ s
    exact TranslationGates.contDiff_field _ _ _

theorem divergence_field (hν : 0 < ν) (t : ℝ) (X : Coord 2) :
    divergence (field A ν) t X = 0 := by
  obtain ⟨Q, hQ⟩ := exists_nat_gt t
  have heq := funext (field_eq_finite A ν hν hQ)
  rw [SpatialCalculus.divergence_congr_at
    (v := fun s X => ∑ n ∈ Finset.range Q, stage A ν n s X) t X heq]
  have hs (n : ℕ) (_ : n ∈ Finset.range Q) (s : ℝ) :
      ContDiff ℝ ∞ (stage A ν n s) :=
    SpatialCalculus.contDiff_slice (contDiff_stage A ν n) s
  exact (SpatialCalculus.divergence_sum (Finset.range Q) (stage A ν) hs t X).trans
    (by simp only [divergence_stage, Finset.sum_const_zero])

theorem force_eq_triangular (hν : 0 < ν) (p : Coord 2) {t : ℝ} (ht : 0 ≤ t) (X : Coord 3) :
    force A ν p t X =
      triangularForce ν (field A ν) (impulse p) t X := by
  simp only [force, lift, projection_apply,
    residual_eq_horizontalResidual ν (a := field A ν) (contDiff_field A ν hν) ht,
    triangularForce, liftVelocity, uncurry_apply_pair]

end VelocityDetection.RoutingArray
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailJets
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators

theorem contDiff_entry {n a : ℕ} (J : compatibleJets n a) (r k : ℕ)
    (hkr : k + r ≤ a) (w : Fin k → Fin n) :
    ContDiff ℝ r (fun X => (entry J k (by omega) w).val.1 X) := by
  induction r generalizing k with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    convert (entry J k (by omega) w).val.1.continuous using 1
    all_goals try with_reducible_and_instances rfl
  | succ r ih =>
    have hka : k < a := by omega
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    refine ⟨gradient J.val ⟨k, hka⟩ w, ?_, entry_hasFDerivAt J k hka w⟩
    apply ContDiff.sum
    intro i _
    have hh := ih (k + 1) (by omega) (Fin.cons i w)
    exact hh.smul contDiff_const

theorem contDiff_value {n a : ℕ} (J : compatibleJets n a) : ContDiff ℝ a (value J) :=
  contDiff_entry J a 0 (by omega) Fin.elim0

end VelocityDetection.TailSpace.Jets
end

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators

theorem value_average {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (s : ℝ) (J : compatibleJets n a) (X : Coord n) :
    value (average k s J) X = ∫ Y, k Y * value J (X + s • Y) := by
  have hh := (evaluate (a := a) X).integral_comp_comm (integrable_average hk s J)
  simpa only [evaluate_apply, map_smul, translate_value, smul_eq_mul, average] using hh.symm

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceIntegrableCompatible
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.entry_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrictL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_product _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSmoothCompact _root_.OAI.VelocityDetection.TailSpace.Jets.value_ofSupportedCurve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

theorem value_differentiate {n a : ℕ} (i : Fin n) (J : compatibleJets n (a + 1)) :
    value (differentiate i J) = SpatialCalculus.partialD i (value J) := by
  change (fun X => (entry J 1 (by omega) (Fin.snoc Fin.elim0 i)).val.1 X) = _
  rw [entry_eq_wordPartial]
  simp [wordPartial, show Fin.snoc (α := fun _ => Fin n) Fin.elim0 i 0 = i by
    change Fin.snoc (α := fun _ => Fin n) Fin.elim0 i (Fin.last 0) = i
    exact Fin.snoc_last _ _]

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceContDiffPartialDInfty
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open SpatialCalculus

theorem restrict_ofSupportedCurve {a b : ℕ} (hab : a ≤ b) {f : ScalarField 2}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hs : LocalHorizontalSupport f) (t : ℝ) :
    restrict hab (ofSupportedCurve b hf hs t) = ofSupportedCurve a hf hs t := by
  apply value_injective
  rfl

end VelocityDetection.TailSpace.Jets
end

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

@[simp] theorem restrict_average {n a b : ℕ} (hab : a ≤ b) {k : Coord n → ℝ}
    (hk : Integrable k) (s : ℝ) (J : compatibleJets n b) :
    restrict hab (average k s J) = average k s (restrict hab J) := by
  apply value_injective
  ext X
  simp only [restrict_value, value_average hk]

@[simp] theorem restrict_heat {a b : ℕ} (hab : a ≤ b) (ν t : ℝ)
    (J : compatibleJets 2 b) : restrict hab (heat ν t J) = heat ν t (restrict hab J) := by
  exact restrict_average hab (HeatKernels.integrable_normal 2) _ J

@[simp] theorem restrict_heatGradient {a b : ℕ} (hab : a ≤ b) (ν t : ℝ)
    (i : Fin 2) (J : compatibleJets 2 b) :
    restrict hab (heatGradient ν t i J) = heatGradient ν t i (restrict hab J) := by
  change restrictL hab ((-(Real.sqrt (2 * ν * t))⁻¹) •
    average (HeatKernels.momentKernel i) (-Real.sqrt (2 * ν * t)) J) = _
  rw [map_smul]
  change _ • restrict hab (average _ _ J) = _
  rw [restrict_average hab (HeatKernels.integrable_momentKernel i)]
  rfl

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_WeakVolterraIntegrableCausal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.WeakVolterra
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ} (hT : 0 ≤ T) (K : ℝ → ℝ → E →L[ℝ] E) (β : ℝ → ℝ)
variable (hK : ContinuousOn (fun p : ℝ × ℝ × E => K p.1 p.2.1 p.2.2) (Ioi (0 : ℝ) ×ˢ univ))
variable (hβ : IntegrableOn β (Ioc (0 : ℝ) T))
variable (hβ0 : ∀ s ∈ Ioc (0 : ℝ) T, 0 ≤ β s)
variable (hbound : ∀ s ∈ Ioc (0 : ℝ) T, ∀ r : ℝ, ∀ v : E, ‖K s r v‖ ≤ β s * ‖v‖)

include hK hβ hβ0 hbound

theorem integrable_causal (q : Curve T E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s => K s (t - s) (extend hT q (t - s))) (Ioc (0 : ℝ) t) := by
  have hh := (integrableOn_indicator_iff measurableSet_Iic).mp
    (integrable_raw hT K β hK hβ hβ0 hbound q t)
  simpa only [Iic_inter_Ioc_of_le ht.2] using hh

end VelocityDetection.WeakVolterra
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarMild
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.short_curve _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.driftKernel_apply _root_.OAI.VelocityDetection.PeriodicMild.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra
variable {T S ν : ℝ} {a b : ℕ}

theorem evolution_mild (hT : 0 ≤ T) (hν : 0 < ν) (W : Fin 2 → TimeCurve T a)
    (g : TimeCurve T a) : Mild hT ν W g (evolution hT hν W g) := by
  intro t
  have hh := (existsUnique_mild hT hν W g).exists.choose_spec t
  simpa only [sourceCurve_apply, driftKernel_apply, integral_neg, sub_eq_add_neg,
    evolution] using hh

theorem mild_unique (hT : 0 ≤ T) (hν : 0 < ν) (W : Fin 2 → TimeCurve T a)
    (g : TimeCurve T a) {q r : TimeCurve T a}
    (hq : Mild hT ν W g q) (hr : Mild hT ν W g r) : q = r := by
  apply (existsUnique_mild hT hν W g).unique
  · intro t
    simpa only [sourceCurve_apply, driftKernel_apply, integral_neg, sub_eq_add_neg] using hq t
  · intro t
    simpa only [sourceCurve_apply, driftKernel_apply, integral_neg, sub_eq_add_neg] using hr t

theorem integrableOn_source (hT : 0 ≤ T) (g : TimeCurve T a) (ν t : ℝ) :
    IntegrableOn (fun s => heat ν s (extend hT g (t - s))) (Ioc (0 : ℝ) t) := by
  have hc : Continuous (fun s : ℝ => heat ν s (extend hT g (t - s))) :=
    by
      change Continuous ((fun p : ℝ × E a => heat ν p.1 p.2) ∘
        (fun s : ℝ => (s, extend hT g (t - s))))
      apply Continuous.comp
      · exact continuous_heat_joint (a := a) ν
      · exact continuous_id.prodMk ((continuous_extend hT g).comp (continuous_const.sub continuous_id))
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem integrableOn_drift (hT : 0 ≤ T) (hν : 0 < ν)
    (W : Fin 2 → TimeCurve T a) (q : TimeCurve T a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s => driftKernel hT (ν := ν) W s (t - s) (extend hT q (t - s)))
      (Ioc (0 : ℝ) t) :=
  integrable_causal hT (driftKernel hT (ν := ν) W) (driftBound (ν := ν) W)
    (continuousOn_driftKernel hT hν W) (integrableOn_driftBound hT W)
    (fun s _ => driftBound_nonneg W s) (fun _ hs r J => norm_driftKernel_le hT hν W hs.1 r J) q ht

@[simp] theorem restrict_sourceCurve (hT : 0 ≤ T) (hab : a ≤ b) (g : TimeCurve T b)
    (ν : ℝ) (t : Icc (0 : ℝ) T) :
    restrict hab (sourceCurve hT (ν := ν) g t) =
      sourceCurve hT (ν := ν) (lowerCurve hab g) t := by
  simp only [sourceCurve_apply, extend_lowerCurve]
  change restrictL hab (∫ s in Ioc (0 : ℝ) t.val, heat ν s (extend hT g (t.val - s))) = _
  rw [← (restrictL hab).integral_comp_comm (integrableOn_source hT g ν t.val)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s _
  exact restrict_heat hab ν s _

@[simp] theorem restrict_driftKernel (hT : 0 ≤ T) (hab : a ≤ b)
    (W : Fin 2 → TimeCurve T b) (ν s r : ℝ) (J : E b) :
    restrict hab (driftKernel hT (ν := ν) W s r J) =
      driftKernel hT (ν := ν) (fun i => lowerCurve hab (W i)) s r (restrict hab J) := by
  simp only [driftKernel_apply]
  change restrictL hab (-∑ i : Fin 2, _) = _
  rw [map_neg, map_sum]
  simp only [restrictL_apply, restrict_heatGradient, restrict_product, extend_lowerCurve]

theorem lower_evolution (hT : 0 ≤ T) (hν : 0 < ν) (hab : a ≤ b)
    (W : Fin 2 → TimeCurve T b) (g : TimeCurve T b) :
    lowerCurve hab (evolution hT hν W g) =
      evolution hT hν (fun i => lowerCurve hab (W i)) (lowerCurve hab g) := by
  apply mild_unique hT hν _ _ ?_ (evolution_mild hT hν _ _)
  intro t
  let q := evolution hT hν W g
  have hh := congrArg (restrictL hab) (evolution_mild hT hν W g t)
  rw [map_add, ← (restrictL hab).integral_comp_comm (integrableOn_drift hT hν W q t.property)] at hh
  simpa only [restrictL_apply, restrict_sourceCurve, restrict_driftKernel,
    lowerCurve_apply, extend_lowerCurve] using hh

theorem extend_shortCurve (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (q : TimeCurve T a) {r : ℝ} (hr : r ∈ Icc 0 S) :
    extend hS (shortCurve hST q) r = extend hT q r := by
  rw [extend_of_mem _ _ hr, extend_of_mem _ _ ⟨hr.1, hr.2.trans hST⟩]
  rfl

theorem short_driftKernel (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T)
    (W : Fin 2 → TimeCurve T a) (q : TimeCurve T a) (ν s : ℝ) {r : ℝ}
    (hr : r ∈ Icc 0 S) :
    driftKernel hS (ν := ν) (fun i => shortCurve hST (W i)) s r
      (extend hS (shortCurve hST q) r) =
      driftKernel hT (ν := ν) W s r (extend hT q r) := by
  simp only [driftKernel_apply, extend_shortCurve hS hT hST _ hr]

theorem short_evolution (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S ≤ T) (hν : 0 < ν)
    (W : Fin 2 → TimeCurve T a) (g : TimeCurve T a) :
    shortCurve hST (evolution hT hν W g) =
      evolution hS hν (fun i => shortCurve hST (W i)) (shortCurve hST g) := by
  apply mild_unique hS hν _ _ ?_ (evolution_mild hS hν _ _)
  intro t
  let t' : Icc (0 : ℝ) T := ⟨t.val, t.property.1, t.property.2.trans hST⟩
  have hh := evolution_mild hT hν W g t'
  change evolution hT hν W g t' = _
  rw [hh, sourceCurve_apply, sourceCurve_apply]
  apply congrArg₂ (· + ·)
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    change heat ν s (extend hT g (t.val - s)) = heat ν s (extend hS (shortCurve hST g) (t.val - s))
    rw [extend_shortCurve hS hT hST g (show t.val - s ∈ Icc 0 S by
      constructor <;> linarith [hs.1, hs.2, t.property.2])]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hr : t.val - s ∈ Icc 0 S := by
      constructor <;> linarith [hs.1, hs.2, t.property.2]
    exact (short_driftKernel hS hT hST W (evolution hT hν W g) ν s hr).symm

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarSupportedData
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicMild.driftKernel_apply _root_.OAI.VelocityDetection.PeriodicMild.extend_lowerCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MildScalar.SupportedData
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra

@[simp] theorem restrict_jets (d : SupportedData) {a b : ℕ} (hab : a ≤ b) (t : ℝ) :
    restrict hab (d.jets b t) = d.jets a t :=
  restrict_ofSupportedCurve hab d.smooth d.support t

@[simp] theorem lower_curve (d : SupportedData) (T : ℝ) {a b : ℕ} (hab : a ≤ b) :
    lowerCurve hab (d.curve T b) = d.curve T a := by
  apply ContinuousMap.ext
  intro t
  exact d.restrict_jets hab t.val

end VelocityDetection.MildScalar.SupportedData
end

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → SupportedData) (g : SupportedData)

@[simp] theorem lower_finiteSolution {T : ℝ} (hT : 0 ≤ T) {a b : ℕ} (hab : a ≤ b) :
    lowerCurve hab (finiteSolution hν W g hT b) = finiteSolution hν W g hT a := by
  simp only [finiteSolution, lower_evolution, SupportedData.lower_curve]

@[simp] theorem short_finiteSolution {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hST : S ≤ T) (a : ℕ) :
    shortCurve hST (finiteSolution hν W g hT a) = finiteSolution hν W g hS a := by
  have hh := short_evolution hS hT hST hν (fun i => (W i).curve T a) (g.curve T a)
  simpa only [finiteSolution, SupportedData.short_curve] using hh

theorem finiteSolution_agree {S T t : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (htS : t ∈ Icc 0 S) (htT : t ∈ Icc 0 T) (a : ℕ) :
    finiteSolution hν W g hS a ⟨t,htS⟩ = finiteSolution hν W g hT a ⟨t,htT⟩ := by
  rcases le_total S T with hST | hTS
  · have hh := congrArg (fun q : TimeCurve S a => q ⟨t,htS⟩)
      (short_finiteSolution hν W g hS hT hST a)
    exact hh.symm
  · have hh := congrArg (fun q : TimeCurve T a => q ⟨t,htT⟩)
      (short_finiteSolution hν W g hT hS hTS a)
    exact hh

theorem globalJets_eq_finite {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T) (a : ℕ) :
    globalJets hν W g a t = finiteSolution hν W g hT a ⟨t,ht⟩ := by
  have hh := finiteSolution_agree hν W g
    (show 0 ≤ max t 0 + 1 by positivity) hT
    (show max t 0 ∈ Icc 0 (max t 0 + 1) from ⟨le_max_right _ _, by linarith⟩)
    (show max t 0 ∈ Icc 0 T by simpa only [max_eq_left ht.1] using ht) a
  simpa only [globalJets, max_eq_left ht.1] using hh

@[simp] theorem restrict_globalJets {a b : ℕ} (hab : a ≤ b) (t : ℝ) :
    restrict hab (globalJets hν W g b t) = globalJets hν W g a t := by
  exact congrArg (fun q => q ⟨max t 0, le_max_right _ _, by linarith⟩)
    (lower_finiteSolution hν W g (show 0 ≤ max t 0 + 1 by positivity) hab)

theorem continuousOn_globalJets (a : ℕ) : ContinuousOn (globalJets hν W g a) (Ici (0 : ℝ)) := by
  intro t ht
  change 0 ≤ t at ht
  let T := t + 1
  have hT : 0 ≤ T := by dsimp [T] <;> linarith [ht]
  have hn : Iio T ∈ 𝓝 t := Iio_mem_nhds (by dsimp [T] <;> linarith)
  have he : globalJets hν W g a =ᶠ[𝓝[Ici (0 : ℝ)] t]
      extend hT (finiteSolution hν W g hT a) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with r hr hTr
    rw [globalJets_eq_finite hν W g hT ⟨hr, le_of_lt hTr⟩,
      extend_of_mem hT _ ⟨hr, le_of_lt hTr⟩]
  apply (continuous_extend hT (finiteSolution hν W g hT a)).continuousWithinAt.congr_of_eventuallyEq
    he ?_
  rw [globalJets_eq_finite hν W g hT ⟨ht, by dsimp [T] <;> linarith⟩,
    extend_of_mem hT _ ⟨ht, by dsimp [T] <;> linarith⟩]

theorem value_globalJets (a : ℕ) (t : ℝ) :
    value (globalJets hν W g a t) = scalar hν W g t := by
  have hh := congrArg value (restrict_globalJets hν W g (Nat.zero_le a) t)
  exact hh

theorem contDiff_scalar_space (t : ℝ) : ContDiff ℝ ∞ (scalar hν W g t) := by
  rw [contDiff_infty]
  intro a
  rw [← value_globalJets hν W g a t]
  exact contDiff_value _

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceNormValueLe
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.HeatKernels.normal_two_neg _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.restrict_jets _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.restrict_driftKernel _root_.OAI.VelocityDetection.MildScalar.restrict_globalJets _root_.OAI.VelocityDetection.MildScalar.restrict_sourceCurve _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open SpatialCalculus HeatKernels

theorem norm_value_le {n a : ℕ} (J : compatibleJets n a) (X : Coord n) :
    ‖value J X‖ ≤ ‖J‖ :=
  (norm_compatible_apply_le (entry J 0 (by omega) Fin.elim0) X).trans
    (norm_entry_le J 0 (by omega) Fin.elim0)

theorem partialD_scaled_value {a : ℕ} (J : compatibleJets 2 (a + 1))
    (X : Coord 2) (s : ℝ) (i : Fin 2) (Y : Coord 2) :
    partialD i (fun Z => value J (X + s • Z)) Y =
      s * value (differentiate i J) (X + s • Y) := by
  have hh (Z : Coord 2) := (hasFDerivAt_value J (X + s • Z)).comp Z
    (((hasFDerivAt_id Z).const_smul s).const_add X)
  simp only [Pi.smul_apply, comp_def, id_eq] at hh
  rw [partialD_eq_fderiv i (fun Z => (hh Z).differentiableAt), (hh Y).fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, firstGradient, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  simp [Pi.single_apply]

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceIntegrableKernelValue
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.restrict_jets _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.restrict_driftKernel _root_.OAI.VelocityDetection.MildScalar.restrict_globalJets _root_.OAI.VelocityDetection.MildScalar.restrict_sourceCurve _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplaceL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat _root_.OAI.VelocityDetection.TailSpace.Jets.restrict_restrict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open SpatialCalculus HeatKernels

theorem integrable_kernel_value {n a : ℕ} {k : Coord n → ℝ} (hk : Integrable k)
    (J : compatibleJets n a) (X : Coord n) (s : ℝ) :
    Integrable (fun Y => k Y * value J (X + s • Y)) := by
  have hs : Continuous (fun Y : Coord n => s • Y) := continuous_id.const_smul s
  have hc : Continuous (fun Y : Coord n => value J (X + s • Y)) :=
    (contDiff_value J).continuous.comp (continuous_const.add hs)
  exact hk.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall (fun Y => norm_value_le J _))

theorem moment_average_eq {a : ℕ} (J : compatibleJets 2 (a + 1)) (s : ℝ) (i : Fin 2) :
    average (momentKernel i) s (restrict (Nat.le_succ a) J) =
      s • average (normal 2) s (differentiate i J) := by
  apply value_injective
  ext X
  simp only [value_average (integrable_momentKernel i), restrict_value, value_smul,
    Pi.smul_apply, smul_eq_mul, value_average (integrable_normal 2)]
  have hu : Differentiable ℝ (fun Y => value J (X + s • Y)) := by
    apply ((contDiff_value J).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp
    exact (differentiable_const X).add (differentiable_id.const_smul s)
  have hn : Differentiable ℝ (normal 2) := contDiff_normal.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hd (Y : Coord 2) : fderiv ℝ (normal 2) Y (Pi.single i 1) = -momentKernel i Y := by
    rw [← partialD_eq_fderiv i hn, partialD_normal]
  have hdu (Y : Coord 2) : fderiv ℝ (fun Z => value J (X + s • Z)) Y (Pi.single i 1) =
      s * value (differentiate i J) (X + s • Y) := by
    rw [← partialD_eq_fderiv i hu, partialD_scaled_value]
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := normal 2) (g := fun Y => value J (X + s • Y)) (v := Pi.single i 1)
    (by simp only [hd, neg_mul]; exact (integrable_kernel_value (integrable_momentKernel i) J X s).neg)
    (by
      simp only [hdu]
      simpa only [mul_left_comm] using
        (integrable_kernel_value (integrable_normal 2) (differentiate i J) X s).const_mul s)
    (integrable_kernel_value (integrable_normal 2) J X s)
    (fun Y _ => hn Y) (fun Y _ => hu Y)
  simp only [hd, hdu, neg_mul, integral_neg, neg_neg] at hh
  rw [show (fun Y => normal 2 Y * (s * value (differentiate i J) (X + s • Y))) =
    (fun Y => s * (normal 2 Y * value (differentiate i J) (X + s • Y))) by
      ext Y; ring, integral_const_mul] at hh
  exact hh.symm

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceRestrictRestrict
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.restrict_jets _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.restrict_driftKernel _root_.OAI.VelocityDetection.MildScalar.restrict_globalJets _root_.OAI.VelocityDetection.MildScalar.restrict_sourceCurve _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar _root_.OAI.VelocityDetection.TailSpace.Jets.differentiateL_apply _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_heat _root_.OAI.VelocityDetection.TailSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.TailSpace.Jets.heatExtension_of_nonneg _root_.OAI.VelocityDetection.TailSpace.Jets.laplace_heat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open HeatKernels SpatialCalculus

@[simp] theorem restrict_differentiate {n a b : ℕ} (hab : a ≤ b) (i : Fin n)
    (J : compatibleJets n (b + 1)) :
    restrict hab (differentiate i J) =
      differentiate i (restrict (Nat.add_le_add_right hab 1) J) := by
  apply value_injective
  simp only [restrict_value, value_differentiate]

theorem heatGradient_restrict {a : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (i : Fin 2) (J : compatibleJets 2 (a + 1)) :
    heatGradient ν t i (restrict (Nat.le_succ a) J) = heat ν t (differentiate i J) := by
  have hr : Real.sqrt (2 * ν * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  change -(Real.sqrt (2 * ν * t))⁻¹ • average (momentKernel i)
    (-Real.sqrt (2 * ν * t)) (restrict (Nat.le_succ a) J) = _
  rw [moment_average_eq, smul_smul]
  simp only [neg_mul_neg, inv_mul_cancel₀ hr, one_smul]
  rfl

theorem value_laplaceJet {n a : ℕ} (J : compatibleJets n (a + 2)) (X : Coord n) :
    value (laplaceJet J) X = ∑ i : Fin n, partialD i (partialD i (value J)) X := by
  change evaluate X (∑ i : Fin n, differentiate i (differentiate i J)) = _
  rw [map_sum]
  simp only [evaluate_apply, value_differentiate]

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceHeatExtension
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.curve_apply _root_.OAI.VelocityDetection.MildScalar.SupportedData.jets_value _root_.OAI.VelocityDetection.MildScalar.SupportedData.restrict_jets _root_.OAI.VelocityDetection.MildScalar.driftKernel_apply _root_.OAI.VelocityDetection.MildScalar.extend_lowerCurve _root_.OAI.VelocityDetection.MildScalar.lowerCurve_apply _root_.OAI.VelocityDetection.MildScalar.restrict_driftKernel _root_.OAI.VelocityDetection.MildScalar.restrict_globalJets _root_.OAI.VelocityDetection.MildScalar.restrict_sourceCurve _root_.OAI.VelocityDetection.MildScalar.shortCurve_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

@[simp] theorem restrict_laplace {n a b : ℕ} (hab : a ≤ b)
    (J : compatibleJets n (b+2)) :
    restrict hab (laplaceJet J) = laplaceJet (restrict (Nat.add_le_add_right hab 2) J) := by
  change restrictL hab (∑ i : Fin n, differentiate i (differentiate i J)) = _
  rw [map_sum]
  simp only [restrictL_apply, restrict_differentiate, laplaceJet]

end VelocityDetection.TailSpace.Jets
end

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

theorem hasDerivAt_of_evaluations {a : ℕ} {F G : ℝ → compatibleJets 2 a}
    (hG : Continuous G)
    (hd : ∀ t X, HasDerivAt (fun s => value (F s) X) (value (G t) X) t) (t : ℝ) :
    HasDerivAt F (G t) t := by
  have he (s : ℝ) : F s = F 0 + ∫ r in (0:ℝ)..s, G r := by
    apply value_injective
    funext X
    change value (F s) X = evaluate X (F 0 + ∫ r in (0:ℝ)..s, G r)
    rw [map_add]
    have hh := (evaluate (a := a) X).intervalIntegral_comp_comm (μ := volume)
      (hG.intervalIntegrable 0 s)
    rw [← hh]
    simp only [evaluate_apply]
    have hc : Continuous (fun r : ℝ => value (G r) X) := (evaluate X).continuous.comp hG
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r X)
      (hc.intervalIntegrable 0 s)]
    ring
  let : SecondCountableTopologyEither ℝ (compatibleJets 2 a) :=
    secondCountableTopologyEither_of_left _ _
  have hh := (intervalIntegral.integral_hasDerivAt_right (E := compatibleJets 2 a)
    (hG.intervalIntegrable 0 t) hG.stronglyMeasurable.stronglyMeasurableAtFilter
    hG.continuousAt).const_add (F 0)
  exact hh.congr_of_eventuallyEq (Eventually.of_forall he)

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarTimeDerivative
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.MildScalar.valueTailL_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MildScalar.SupportedData
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets

theorem hasDerivAt_scalar (d : SupportedData) (t : ℝ) (X : Coord 2) :
    HasDerivAt (fun s => d.scalar s X) (d.timeDerivative.scalar t X) t := by
  have hh := (d.smooth.differentiable (by simp) (t,X)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t X))
  simpa only [comp_def, id_eq, uncurry_apply_pair, timeDerivative, JointCalculus.dAlong] using hh

theorem hasDerivAt_jets (d : SupportedData) (a : ℕ) (t : ℝ) :
    HasDerivAt (d.jets a) (d.timeDerivative.jets a t) t := by
  apply hasDerivAt_of_evaluations (d.timeDerivative.continuous_jets a)
  intro r X
  exact d.hasDerivAt_scalar r X

theorem contDiff_jets_nat (k : ℕ) (d : SupportedData) (a : ℕ) :
    ContDiff ℝ k (d.jets a) := by
  induction k generalizing d with
  | zero => exact contDiff_zero.mpr (d.continuous_jets a)
  | succ k ih =>
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (d.timeDerivative.jets a t), ?_, ?_⟩
    · exact (ContinuousLinearMap.smulRightL ℝ ℝ (E a) 1).contDiff.comp (ih d.timeDerivative)
    · intro t
      exact (d.hasDerivAt_jets a t).hasFDerivAt

end VelocityDetection.MildScalar.SupportedData
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailSpaceContinuousProduct
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

theorem continuous_product {n a : ℕ} :
    Continuous (fun p : compatibleJets n a × compatibleJets n a => product p.1 p.2) := by
  have hc : Continuous (fun p : compatibleJets n a × compatibleJets n a => productL n a p.1) :=
    (productL n a).continuous.comp continuous_fst
  exact hc.clm_apply continuous_snd

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarGlobalJetsClamp
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instCompleteSpaceSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → SupportedData) (g : SupportedData)

@[simp] theorem globalJets_clamp (a : ℕ) (t : ℝ) :
    globalJets hν W g a (max t 0) = globalJets hν W g a t := by
  exact globalJets_eq_finite hν W g
    (show 0 ≤ max t 0 + 1 by positivity)
    (show max t 0 ∈ Icc 0 (max t 0 + 1) from ⟨le_max_right _ _, by linarith⟩) a

theorem continuous_globalJets (a : ℕ) : Continuous (globalJets hν W g a) := by
  have hh := (continuousOn_globalJets hν W g a).comp_continuous
    (continuous_id.max continuous_const) (fun t : ℝ => le_max_right t 0)
  simp only [Function.comp_def, globalJets_clamp, id_eq] at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl

theorem continuous_pdeSource (a : ℕ) : Continuous (pdeSource hν W g a) := by
  have hm (i : Fin 2) : Continuous (fun t : ℝ =>
      product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t)) :=
    continuous_product.comp
      (((W i).continuous_jets (a+1)).prodMk (continuous_globalJets hν W g (a+1)))
  have hd (i : Fin 2) : Continuous (fun t : ℝ =>
      differentiate i (product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t))) :=
    (differentiateL (n := 2) (a := a) i).continuous.comp (hm i)
  exact (g.continuous_jets a).sub (continuous_finsetSum _ (fun i _ => hd i))

@[simp] theorem restrict_pdeSource {a b : ℕ} (hab : a ≤ b) (t : ℝ) :
    restrict hab (pdeSource hν W g b t) = pdeSource hν W g a t := by
  change restrictL hab (g.jets b t - ∑ i : Fin 2,
    differentiate i (product ((W i).jets (b+1) t) (globalJets hν W g (b+1) t))) = _
  rw [map_sub, map_sum]
  simp only [restrictL_apply, SupportedData.restrict_jets, restrict_differentiate,
    restrict_product, restrict_globalJets, pdeSource]

private theorem drift_global {T : ℝ} (hT : 0 ≤ T) {r s : ℝ}
    (hr : r ∈ Icc 0 T) (hs : 0 < s) (a : ℕ) :
    driftKernel hT (ν := ν) (fun i => (W i).curve T a) s r
      (extend hT (finiteSolution hν W g hT a) r) =
      -∑ i : Fin 2, heat ν s (differentiate i
        (product ((W i).jets (a+1) r) (globalJets hν W g (a+1) r))) := by
  simp only [driftKernel_apply, extend_of_mem hT _ hr, SupportedData.curve_apply]
  rw [← globalJets_eq_finite hν W g hT hr a]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hh := heatGradient_restrict hν hs i
    (product ((W i).jets (a+1) r) (globalJets hν W g (a+1) r))
  simpa only [restrict_product, SupportedData.restrict_jets, restrict_globalJets] using hh

theorem globalJets_mild (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    globalJets hν W g a t =
      (∫ s in Ioc (0:ℝ) t, heat ν s (extend ht (g.curve t a) (t-s))) +
        ∫ s in Ioc (0:ℝ) t,
          driftKernel ht (ν := ν) (fun i => (W i).curve t a) s (t-s)
            (extend ht (finiteSolution hν W g ht a) (t-s)) := by
  have he := evolution_mild ht hν (fun i => (W i).curve t a) (g.curve t a)
    (show Icc (0:ℝ) t from ⟨t,ht,le_rfl⟩)
  change finiteSolution hν W g ht a ⟨t,ht,le_rfl⟩ = _ at he
  rw [← globalJets_eq_finite hν W g ht ⟨ht,le_rfl⟩ a] at he
  rw [sourceCurve_apply] at he
  change globalJets hν W g a t =
    (∫ s in Ioc (0:ℝ) t, heat ν s (extend ht (g.curve t a) (t-s))) +
      ∫ s in Ioc (0:ℝ) t,
        driftKernel ht (ν := ν) (fun i => (W i).curve t a) s (t-s)
          (extend ht (finiteSolution hν W g ht a) (t-s)) at he
  exact he

private theorem heat_sub_sum (a : ℕ) (ν s : ℝ) (v : E a) (z : Fin 2 → E a) :
    heat ν s (v - ∑ i, z i) = heat ν s v + -(∑ i, heat ν s (z i)) := by
  have h := (heat (a := a) ν s).map_sub v (∑ i, z i)
  have hh := map_sum (heat (a := a) ν s) z Finset.univ
  rw [hh] at h
  exact h.trans (sub_eq_add_neg _ _)

private theorem combined_integrands (a : ℕ) {t s : ℝ} (ht : 0 ≤ t)
    (hs : s ∈ Ioc (0:ℝ) t) :
    heat ν s (extend ht (g.curve t a) (t-s)) +
      driftKernel ht (ν := ν) (fun i => (W i).curve t a) s (t-s)
        (extend ht (finiteSolution hν W g ht a) (t-s)) =
      heat ν s (pdeSource hν W g a (t-s)) := by
  have hr : t-s ∈ Icc 0 t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [extend_of_mem ht (g.curve t a) hr, SupportedData.curve_apply,
    drift_global hν W g ht hr hs.1 a]
  exact (heat_sub_sum a ν s (g.jets a (t-s)) (fun i =>
    differentiate i (product ((W i).jets (a+1) (t-s))
      (globalJets hν W g (a+1) (t-s))))).symm

theorem globalJets_integral (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    globalJets hν W g a t =
      ∫ s in Ioc (0:ℝ) t, heat ν s (pdeSource hν W g a (t-s)) := by
  have he := globalJets_mild hν W g a ht
  have hiS := integrableOn_source ht (g.curve t a) ν t
  have hiD := integrableOn_drift ht hν (fun i => (W i).curve t a)
    (finiteSolution hν W g ht a) (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)
  rw [← integral_add hiS hiD] at he
  refine he.trans ?_
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  exact combined_integrands hν W g a ht hs

end VelocityDetection.MildScalar
end

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → SupportedData) (g : SupportedData)

theorem globalJets_integral_time (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    globalJets hν W g a t =
      ∫ r in (0:ℝ)..t, heat ν (t-r) (pdeSource hν W g a r) := by
  rw [globalJets_integral hν W g a ht]
  rw [← intervalIntegral.integral_of_le ht]
  have hh := intervalIntegral.integral_comp_sub_left
    (f := fun r : ℝ => heat ν (t-r) (pdeSource hν W g a r)) (a := 0) (b := t) t
  simpa only [sub_sub_cancel, sub_self, sub_zero] using hh

@[simp] theorem globalJets_zero (a : ℕ) : globalJets hν W g a 0 = 0 := by
  rw [globalJets_integral_time hν W g a (le_refl 0), intervalIntegral.integral_same]

@[simp] theorem globalJets_nonpos (a : ℕ) {t : ℝ} (ht : t ≤ 0) :
    globalJets hν W g a t = 0 := by
  rw [← globalJets_clamp hν W g a t, max_eq_right ht, globalJets_zero]

theorem continuous_timeGenerator (a : ℕ) : Continuous (timeGenerator hν W g a) := by
  have hc : Continuous (fun t : ℝ => laplaceJet (globalJets hν W g (a+2) t)) :=
    (laplaceL 2 a).continuous.comp (continuous_globalJets hν W g (a+2))
  exact (hc.const_smul ν).add (continuous_pdeSource hν W g a)

theorem scalar_C1Tails : TailSpace.C1Tails (scalar hν W g) := by
  let F : ℝ → TailSpace.compatible 2 := fun t => valueTailL 0 (globalJets hν W g 0 t)
  let G : ℝ → TailSpace.compatible 2 := fun t => valueTailL 0 (timeGenerator hν W g 0 t)
  have hF : Continuous F := (valueTailL 0).continuous.comp (continuous_globalJets hν W g 0)
  have hG : Continuous G := (valueTailL 0).continuous.comp (continuous_timeGenerator hν W g 0)
  refine ⟨F, G, hF.continuousOn, hG.continuousOn, fun _ _ => rfl, ?_⟩
  intro t ht
  have hh : HasFDerivAt (valueTailL 0) (valueTailL 0) (globalJets hν W g 0 t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E 0)
      (F := TailSpace.compatible 2) (valueTailL 0)
  have hc := HasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ)
    (F := E 0) (E := TailSpace.compatible 2) (l := valueTailL 0)
    (l' := valueTailL 0) t hh (hasDerivWithinAt_globalJets hν W g 0 ht)
  exact hc

end VelocityDetection.MildScalar
end

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → SupportedData) (g : SupportedData)
variable (hg : ∀ t : ℝ, t ≤ 0 → ∀ X, g.scalar t X = 0)
include hg

theorem sourceJets_nonpos (a : ℕ) {t : ℝ} (ht : t ≤ 0) : g.jets a t = 0 := by
  apply value_injective
  funext X
  exact hg t ht X

@[simp] theorem timeGenerator_nonpos (a : ℕ) {t : ℝ} (ht : t ≤ 0) :
    timeGenerator hν W g a t = 0 := by
  have hm (i : Fin 2) :
      product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t) = 0 := by
    rw [globalJets_nonpos hν W g (a+1) ht]
    exact (productL 2 (a+1) ((W i).jets (a+1) t)).map_zero
  simp only [timeGenerator, pdeSource, sourceJets_nonpos g hg a ht,
    globalJets_nonpos hν W g (a+2) ht, ← laplaceL_apply, map_zero,
    hm, ← differentiateL_apply, map_zero, smul_zero, Finset.sum_const_zero,
    sub_zero, zero_add]

theorem hasDerivAt_globalJets (a : ℕ) (t : ℝ) :
    HasDerivAt (globalJets hν W g a) (timeGenerator hν W g a t) t := by
  by_cases ht : 0 < t
  · exact (hasDerivWithinAt_globalJets hν W g a ht.le).hasDerivAt (Ici_mem_nhds ht)
  · have ht' : t ≤ 0 := le_of_not_gt ht
    rw [timeGenerator_nonpos hν W g hg a ht']
    by_cases hlt : t < 0
    · apply (hasDerivAt_const t (0 : E a)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hlt] with r hr
      exact globalJets_nonpos hν W g a (le_of_lt hr)
    · have he : t = 0 := le_antisymm ht' (le_of_not_gt hlt)
      subst t
      have hl : HasDerivWithinAt (globalJets hν W g a) 0 (Iic (0:ℝ)) 0 := by
        apply (hasDerivWithinAt_const (0:ℝ) (Iic 0) (0 : E a)).congr_of_mem
        · intro r hr
          exact globalJets_nonpos hν W g a hr
        · exact (show (0:ℝ) ∈ Iic (0:ℝ) from le_refl (0:ℝ))
      have hr := hasDerivWithinAt_globalJets hν W g a (le_refl 0)
      rw [timeGenerator_nonpos hν W g hg a (le_refl 0)] at hr
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr

theorem contDiff_globalJets_nat (k : ℕ) (a : ℕ) :
    ContDiff ℝ k (globalJets hν W g a) := by
  induction k generalizing a with
  | zero => exact contDiff_zero.mpr (continuous_globalJets hν W g a)
  | succ k ih =>
    have hp : ContDiff ℝ k (pdeSource hν W g a) := by
      have hm (i : Fin 2) : ContDiff ℝ k (fun t : ℝ =>
          product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t)) :=
        ((productL 2 (a+1)).contDiff.comp
          ((W i).contDiff_jets_nat k (a+1))).clm_apply (ih (a+1))
      have hd (i : Fin 2) : ContDiff ℝ k (fun t : ℝ =>
          differentiate i (product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t))) :=
        (differentiateL (n := 2) (a := a) i).contDiff.comp (hm i)
      exact (g.contDiff_jets_nat k a).sub (ContDiff.sum (fun i _ => hd i))
    have hg' : ContDiff ℝ k (timeGenerator hν W g a) :=
      (((laplaceL 2 a).contDiff.comp (ih (a+2))).const_smul ν).add hp
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (timeGenerator hν W g a t), ?_, ?_⟩
    · exact (ContinuousLinearMap.smulRightL ℝ ℝ (E a) 1).contDiff.comp hg'
    · intro t
      exact (hasDerivAt_globalJets hν W g hg a t).hasFDerivAt

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_TailEvaluation
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.TailSpace.Jets
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open MildScalar

theorem continuous_uncurry_value {a : ℕ} {J : ℝ → compatibleJets 2 a}
    (hJ : Continuous J) : Continuous (fun p : ℝ × Coord 2 => value (J p.1) p.2) := by
  have hc : Continuous (fun t : ℝ => (valueTailL a (J t)).val.1) :=
    (TailSpace.toC0 2).continuous.comp ((valueTailL a).continuous.comp hJ)
  have hb : Continuous (fun t : ℝ => (valueTailL a (J t)).val.1.toBCF) :=
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp hc
  exact (hb.comp continuous_fst).eval continuous_snd

theorem hasDerivAt_value_curve {a : ℕ} {J : ℝ → compatibleJets 2 a}
    {J' : compatibleJets 2 a} {t : ℝ} (hJ : HasDerivAt J J' t) (X : Coord 2) :
    HasDerivAt (fun r => value (J r) X) (value J' X) t := by
  have he : HasFDerivAt (evaluate X : compatibleJets 2 a →L[ℝ] ℝ)
      (evaluate X) (J t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := compatibleJets 2 a) (F := ℝ) (evaluate X)
  exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := compatibleJets 2 a) (E := ℝ)
    (l := evaluate X) (l' := evaluate X) t he hJ

theorem contDiff_uncurry_value (a : ℕ) {J : ℝ → compatibleJets 2 a}
    (hJ : ContDiff ℝ a J) : ContDiff ℝ a (fun p : ℝ × Coord 2 => value (J p.1) p.2) := by
  induction a with
  | zero => exact contDiff_zero.mpr (continuous_uncurry_value hJ.continuous)
  | succ a ih =>
    have hdc : ContDiff ℝ a (deriv J) := hJ.deriv'
    have hvT : ContDiff ℝ a (fun p : ℝ × Coord 2 => value (deriv J p.1) p.2) := by
      have hl : ContDiff ℝ a (fun t : ℝ => restrict (Nat.le_succ a) (deriv J t)) :=
        (restrictL (n := 2) (Nat.le_succ a)).contDiff.comp hdc
      simpa only [restrict_value] using ih hl
    have hJ' : ContDiff ℝ a J := hJ.of_le (by exact_mod_cast Nat.le_succ a)
    have hvX (i : Fin 2) :
        ContDiff ℝ a (fun p : ℝ × Coord 2 => value (differentiate i (J p.1)) p.2) :=
      ih ((differentiateL (n := 2) (a := a) i).contDiff.comp hJ')
    let dT : ℝ → Coord 2 → ℝ →L[ℝ] ℝ := fun t X =>
      (1 : ℝ →L[ℝ] ℝ).smulRight (value (deriv J t) X)
    let dX : ℝ → Coord 2 → Coord 2 →L[ℝ] ℝ := fun t X =>
      firstGradient (fun i => differentiate i (J t)) X
    have hT : ContDiff ℝ a (uncurry dT) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff.comp hvT
    have hX : ContDiff ℝ a (uncurry dX) := by
      change ContDiff ℝ a (fun p : ℝ × Coord 2 =>
        ∑ i : Fin 2, value (differentiate i (J p.1)) p.2 •
          (ContinuousLinearMap.proj i : Coord 2 →L[ℝ] ℝ))
      apply ContDiff.sum
      intro i _
      exact (hvX i).smul contDiff_const
    have hD : ContDiff ℝ a (fun p : ℝ × Coord 2 => (dT p.1 p.2).coprod (dX p.1 p.2)) := by
      apply contDiff_clm_apply_iff.mpr
      intro v
      change ContDiff ℝ a (fun p : ℝ × Coord 2 => dT p.1 p.2 v.1 + dX p.1 p.2 v.2)
      exact (hT.clm_apply contDiff_const).add (hX.clm_apply contDiff_const)
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun p : ℝ × Coord 2 => (dT p.1 p.2).coprod (dX p.1 p.2), hD, ?_⟩
    intro p
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (E₁ := ℝ) (E₂ := Coord 2)
      (F := ℝ) (f := fun t X => value (J t) X) (f₁ := dT) (f₂ := dX)
    · apply Eventually.of_forall
      intro r
      exact (hasDerivAt_value_curve ((hJ.differentiable (by simp) r.1).hasDerivAt) r.2).hasFDerivAt
    · apply Eventually.of_forall
      intro r
      exact hasFDerivAt_value (J r.1) r.2
    · exact hT.continuous.continuousAt
    · exact hX.continuous.continuousAt

end VelocityDetection.TailSpace.Jets
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MildScalarContDiffScalar
attribute [-instance] _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedAddCommGroupSubtypeDataMemSubmoduleRealCompatibleJets _root_.OAI.VelocityDetection.PeriodicSpace.Jets.instNormedSpaceRealSubtypeDataMemSubmoduleCompatibleJets
attribute [-simp] _root_.OAI.VelocityDetection.JointCalculus.horizontalLinear_apply _root_.OAI.VelocityDetection.JointCalculus.projection_apply _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero _root_.OAI.VelocityDetection.RoutingArray.driftData_scalar _root_.OAI.VelocityDetection.SmoothProfiles.impulseData_scalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MildScalar
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open TailSpace.Jets WeakVolterra SpatialCalculus
variable {ν : ℝ} (hν : 0 < ν) (W : Fin 2 → SupportedData) (g : SupportedData)

theorem contDiff_scalar (hg : ∀ t : ℝ, t ≤ 0 → ∀ X, g.scalar t X = 0) :
    ContDiff ℝ ∞ (uncurry (scalar hν W g)) := by
  apply contDiff_infty.mpr
  intro a
  have hh := contDiff_uncurry_value a (contDiff_globalJets_nat hν W g hg a a)
  simp only [value_globalJets] at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  rfl

theorem value_timeGenerator (a : ℕ) (t : ℝ) (X : Coord 2) :
    value (timeGenerator hν W g a t) X =
      ν * laplacian (scalar hν W g) t X + g.scalar t X -
        ∑ i : Fin 2, partialD i (fun Y => (W i).scalar t Y * scalar hν W g t Y) X := by
  change evaluate X (ν • laplaceJet (globalJets hν W g (a+2) t) +
    (g.jets a t - ∑ i : Fin 2, differentiate i
      (product ((W i).jets (a+1) t) (globalJets hν W g (a+1) t)))) = _
  rw [map_add, map_smul, map_sub, map_sum]
  simp only [evaluate_apply, value_laplaceJet, value_globalJets,
    SupportedData.jets_value, value_differentiate, value_product]
  change ν * (∑ i : Fin 2, partialD i (partialD i (scalar hν W g t)) X) +
    (g.scalar t X - ∑ i : Fin 2, partialD i
      (fun Y => (W i).scalar t Y * scalar hν W g t Y) X) = _
  change ν * laplacian (scalar hν W g) t X + (g.scalar t X - _) = _
  ring

theorem timeD_scalar {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    timeD (scalar hν W g) t X = value (timeGenerator hν W g 0 t) X := by
  have hh : HasFDerivAt (evaluate X : E 0 →L[ℝ] ℝ) (evaluate X)
      (globalJets hν W g 0 t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E 0) (F := ℝ) (evaluate X)
  have hd := HasFDerivAt.comp_hasDerivWithinAt (𝕜 := ℝ) (F := E 0) (E := ℝ)
    (l := evaluate X) (l' := evaluate X) t hh
    (hasDerivWithinAt_globalJets hν W g 0 ht)
  exact hd.derivWithin (uniqueDiffOn_Ici (0:ℝ) t ht)

theorem scalar_conservation {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    timeD (scalar hν W g) t X +
      ∑ i : Fin 2, partialD i (fun Y => (W i).scalar t Y * scalar hν W g t Y) X =
        ν * laplacian (scalar hν W g) t X + g.scalar t X := by
  rw [timeD_scalar hν W g ht, value_timeGenerator]
  ring

theorem scalar_equation
    (hdiv : ∀ t : ℝ, 0 ≤ t → ∀ X, divergence (fun t X i => (W i).scalar t X) t X = 0)
    {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    timeD (scalar hν W g) t X +
      advection (fun t X i => (W i).scalar t X) (scalar hν W g) t X =
        ν * laplacian (scalar hν W g) t X + g.scalar t X := by
  have hw (i : Fin 2) : ContDiff ℝ ∞ ((W i).scalar t) :=
    (W i).smooth.comp (contDiff_const.prodMk contDiff_id)
  have hp (i : Fin 2) := partialD_mul i (f := (W i).scalar t) (g := scalar hν W g t)
    ((hw i).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    ((contDiff_scalar_space hν W g t).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) X
  have he : (∑ i : Fin 2, partialD i
      (fun Y => (W i).scalar t Y * scalar hν W g t Y) X) =
      advection (fun t X i => (W i).scalar t X) (scalar hν W g) t X := by
    simp only [hp, Finset.sum_add_distrib, ← Finset.sum_mul]
    change divergence (fun t X i => (W i).scalar t X) t X * scalar hν W g t X +
      advection (fun t X i => (W i).scalar t X) (scalar hν W g) t X = _
    rw [hdiv t ht X, zero_mul, zero_add]
  exact he ▸ scalar_conservation hν W g ht X

@[simp] theorem scalar_zero (X : Coord 2) : scalar hν W g 0 X = 0 := by
  simp only [scalar, globalJets_zero]
  rfl

private theorem entryTail_hasDerivWithinAt (k : ℕ) (w : Fin k → Fin 2)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => entryTailL k (le_refl k) w (globalJets hν W g k r))
      (entryTailL k (le_refl k) w (timeGenerator hν W g k t)) (Ici 0) t := by
  exact clm_derivWithin (A := E k) (B := TailSpace.compatible 2) (entryTailL k (le_refl k) w)
    (hasDerivWithinAt_globalJets hν W g k ht)

theorem wordPartial_C1Tails (k : ℕ) (w : Fin k → Fin 2) :
    TailSpace.C1Tails (fun t => wordPartial w (scalar hν W g t)) := by
  let F : ℝ → TailSpace.compatible 2 := fun t => entryTailL k (le_refl k) w (globalJets hν W g k t)
  let G : ℝ → TailSpace.compatible 2 := fun t => entryTailL k (le_refl k) w (timeGenerator hν W g k t)
  have hF : Continuous F := (entryTailL k (le_refl k) w).continuous.comp (continuous_globalJets hν W g k)
  have hG : Continuous G := (entryTailL k (le_refl k) w).continuous.comp (continuous_timeGenerator hν W g k)
  refine ⟨F, G, hF.continuousOn, hG.continuousOn, ?_, ?_⟩
  · intro t X
    change (entry (globalJets hν W g k t) k (le_refl k) w).val.1 X = _
    rw [congrFun (entry_eq_wordPartial _ k (le_refl k) w) X, value_globalJets]
  · intro t ht
    exact entryTail_hasDerivWithinAt hν W g k w ht

theorem scalar_D_Tails (i : Fin 2) :
    TailSpace.ContinuousTails (spatialD i (scalar hν W g)) := by
  have hh := (wordPartial_C1Tails hν W g 1 (fun _ => i)).continuous
  simp only [wordPartial] at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  rfl

theorem scalar_DD_Tails (i j : Fin 2) :
    TailSpace.ContinuousTails (spatialD j (spatialD i (scalar hν W g))) := by
  have hh := (wordPartial_C1Tails hν W g 2 ![j,i]).continuous
  simp only [wordPartial, Matrix.cons_val_zero, Fin.tail_def, Matrix.cons_val_succ] at hh
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  rfl

end VelocityDetection.MildScalar
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_SmoothProfilesLocalSupportImpulse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.SmoothProfiles
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology

theorem impulseData_nonpos (p : Coord 2) (t : ℝ) (ht : t ≤ 0) (X : Coord 2) :
    (impulseData p).scalar t X = 0 :=
  congrFun (impulse_zero_of_time_nonpos p ht) X

end VelocityDetection.SmoothProfiles
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_RoutingSupport
attribute [-simp] _root_.OAI.VelocityDetection.Observation.horizontal_join _root_.OAI.VelocityDetection.PeriodicMild.PeriodicData.jets_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.averageL_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.average_zero_scale _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_average _root_.OAI.VelocityDetection.PeriodicSpace.Jets.differentiate_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.evaluate_apply _root_.OAI.VelocityDetection.PeriodicSpace.Jets.glue_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.gradient_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.restrict_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_entry _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_value _root_.OAI.VelocityDetection.PeriodicSpace.Jets.translate_zero _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_add _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofPeriodicCurve _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofSmoothPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_ofValue _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_product _root_.OAI.VelocityDetection.PeriodicSpace.Jets.value_smul _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_cons _root_.OAI.VelocityDetection.PeriodicSpace.Jets.wordPartial_nil _root_.OAI.VelocityDetection.PeriodicSpace.cover_add _root_.OAI.VelocityDetection.PeriodicSpace.cover_sub _root_.OAI.VelocityDetection.PeriodicSpace.cover_zero _root_.OAI.VelocityDetection.PeriodicSpace.mul_apply _root_.OAI.VelocityDetection.PeriodicSpace.norm_realLift _root_.OAI.VelocityDetection.PeriodicSpace.norm_translate _root_.OAI.VelocityDetection.PeriodicSpace.realLift_add _root_.OAI.VelocityDetection.PeriodicSpace.realLift_apply _root_.OAI.VelocityDetection.PeriodicSpace.realLift_neg _root_.OAI.VelocityDetection.PeriodicSpace.realLift_ofPeriodic _root_.OAI.VelocityDetection.PeriodicSpace.realLift_smul _root_.OAI.VelocityDetection.PeriodicSpace.realLift_sub _root_.OAI.VelocityDetection.PeriodicSpace.realLift_zero _root_.OAI.VelocityDetection.PeriodicSpace.translate_add _root_.OAI.VelocityDetection.PeriodicSpace.translate_apply _root_.OAI.VelocityDetection.PeriodicSpace.translate_zero _root_.OAI.VelocityDetection.Periodization.lattice_add _root_.OAI.VelocityDetection.Periodization.lattice_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.RoutingArray
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Expanding UniformDerivatives JointCalculus SmoothProfiles TailSpace
variable (A : RoutingData) (ν : ℝ)

theorem force_NavierStokes (hν : 0 < ν) (p : Coord 2) (ρ : ScalarField 2)
    (hρ : ∀ t, 0 ≤ t → ∀ X, timeD ρ t X + advection (field A ν) ρ t X =
      ν * laplacian ρ t X + impulse p t X) (hρ0 : ∀ X, ρ 0 X = 0) :
    NavierStokes ν (liftVelocity (field A ν) ρ) 0
      (force A ν p) := by
  have hn := triangular_reduction ν (field A ν) ρ (impulse p)
    (fun t _ => divergence_field A ν hν t) hρ
    (field_at_rest A ν hν (by norm_num)) hρ0
  refine ⟨?_, hn.2⟩
  intro t ht X i
  rw [force_eq_triangular A ν hν p ht]
  exact hn.1 t ht X i

theorem field_C1Tails (hν : 0 < ν) (i : Fin 2) :
    C1Tails (fun t X => field A ν t X i) :=
  c1Tails_of_smooth_support ((contDiff_apply ℝ ℝ i).comp (contDiff_field A ν hν))
    (localSupport_field A ν hν i)

theorem field_D_Tails (hν : 0 < ν) (i k : Fin 2) :
    ContinuousTails (spatialD k (fun t X => field A ν t X i)) :=
  (spatial_c1Tails_of_smooth_support (f := fun t X => field A ν t X i)
    ((contDiff_apply ℝ ℝ i).comp (contDiff_field A ν hν))
    (localSupport_field A ν hν i) k).continuous

theorem field_DD_Tails (hν : 0 < ν) (i k l : Fin 2) :
    ContinuousTails (spatialD l (spatialD k (fun t X => field A ν t X i))) :=
  second_continuousTails_of_smooth_support (f := fun t X => field A ν t X i)
    ((contDiff_apply ℝ ℝ i).comp (contDiff_field A ν hν))
    (localSupport_field A ν hν i) k l

theorem comparisonClass_of_scalar_tails (hν : 0 < ν) {ρ : ScalarField 2}
    (hρ : ContDiff ℝ ∞ (uncurry ρ)) (hr : C1Tails ρ)
    (hD : ∀ i, ContinuousTails (spatialD i ρ))
    (hDD : ∀ i k, ContinuousTails (spatialD k (spatialD i ρ))) :
    Cylinder.ComparisonClass
      (fun t x => liftVelocity (field A ν) ρ t (Cylinder.join x))
      (fun _ _ => 0) := by
  let v : ℝ → Coord 2 → Cylinder.Vect := fun t X =>
    ![field A ν t X 0, field A ν t X 1, ρ t X]
  have heq : (fun t x => liftVelocity (field A ν) ρ t (Cylinder.join x)) =
      (fun (t : ℝ) (x : Cylinder.Space) => v t x.1) := by
    funext t x
    have hh : horizontal (Cylinder.join x) = x.1 :=
      congrArg Prod.fst (Cylinder.split_join x)
    simp only [liftVelocity, hh, v]
  rw [heq]
  apply Cylinder.comparisonClass_lift_of_tails v
  · intro i
    fin_cases i
    · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).comp (contDiff_field A ν hν)
    · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).comp (contDiff_field A ν hν)
    · exact hρ
  · intro i
    fin_cases i
    · exact field_C1Tails A ν hν 0
    · exact field_C1Tails A ν hν 1
    · exact hr
  · intro i k
    fin_cases i
    · exact field_D_Tails A ν hν 0 k
    · exact field_D_Tails A ν hν 1 k
    · exact hD k
  · intro i k l
    fin_cases i
    · exact field_DD_Tails A ν hν 0 k l
    · exact field_DD_Tails A ν hν 1 k l
    · exact hDD k l

theorem contDiff_scalarSolution (hν : 0 < ν) (p : Coord 2) :
    ContDiff ℝ ∞ (uncurry (scalarSolution A ν hν p)) :=
  MildScalar.contDiff_scalar hν _ _ (impulseData_nonpos p)

theorem scalarSolution_C1Tails (hν : 0 < ν) (p : Coord 2) :
    C1Tails (scalarSolution A ν hν p) :=
  MildScalar.scalar_C1Tails hν _ _

theorem scalarSolution_D_Tails (hν : 0 < ν) (p : Coord 2) (i : Fin 2) :
    ContinuousTails (spatialD i (scalarSolution A ν hν p)) :=
  MildScalar.scalar_D_Tails hν _ _ i

theorem scalarSolution_DD_Tails (hν : 0 < ν) (p : Coord 2) (i j : Fin 2) :
    ContinuousTails (spatialD j (spatialD i (scalarSolution A ν hν p))) :=
  MildScalar.scalar_DD_Tails hν _ _ i j

theorem scalarSolution_equation (hν : 0 < ν) (p : Coord 2) {t : ℝ} (ht : 0 ≤ t) (X : Coord 2) :
    timeD (scalarSolution A ν hν p) t X +
      advection (field A ν) (scalarSolution A ν hν p) t X =
        ν * laplacian (scalarSolution A ν hν p) t X + impulse p t X := by
  exact MildScalar.scalar_equation hν (driftData A ν hν) (impulseData p)
    (fun t _ X => divergence_field A ν hν t X) ht X

@[simp] theorem scalarSolution_zero (hν : 0 < ν) (p X : Coord 2) :
    scalarSolution A ν hν p 0 X = 0 :=
  MildScalar.scalar_zero hν _ _ X

theorem velocity_comparisonClass (hν : 0 < ν) (p : Coord 2) :
    Cylinder.ComparisonClass
      (fun t x => velocity A ν hν p t (Cylinder.join x)) (fun _ _ => 0) :=
  comparisonClass_of_scalar_tails A ν hν
    (contDiff_scalarSolution A ν hν p)
    (scalarSolution_C1Tails A ν hν p)
    (scalarSolution_D_Tails A ν hν p)
    (scalarSolution_DD_Tails A ν hν p)

theorem velocity_NavierStokes (hν : 0 < ν) (p : Coord 2) :
    NavierStokes ν (velocity A ν hν p) (fun _ _ => 0)
      (force A ν p) :=
  force_NavierStokes A ν hν p _
    (fun _ ht => scalarSolution_equation A ν hν p ht)
    (scalarSolution_zero A ν hν p)

theorem velocity_unique (hν : 0 < ν) (p : Coord 2) {v : VectorField 3} {q : ScalarField 3}
    (hv : Cylinder.ComparisonClass (fun t x => v t (Cylinder.join x))
      (fun t x => q t (Cylinder.join x)))
    (hNS : NavierStokes ν v q (force A ν p)) :
    ∀ t ≥ 0, (∀ x, v t x = velocity A ν hν p t x) ∧ (∀ x, q t x = 0) :=
  Cylinder.comparison_unique_coordinates hν.le
    (velocity_comparisonClass A ν hν p) hv
    (velocity_NavierStokes A ν hν p) hNS

end VelocityDetection.RoutingArray
end

end OAI
end

section
-- module Solutions.OAIQ539NSV.NavierStokes_VelocityDetection_MachineCylinder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace VelocityDetection.MachineCylinder
open scoped BigOperators Topology ContDiff
open Set Function Filter
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
open scoped Topology ContDiff BigOperators
open scoped Topology ContDiff ZeroAtInfty
open scoped Topology ContDiff ZeroAtInfty BigOperators
open scoped Topology
open scoped Topology ContDiff BigOperators ZeroAtInfty
open Set Function
open Set Function MeasureTheory
open Turing Stacks
variable {b N : ℕ} [NeZero b] [NeZero N]

theorem unique_oai (ν : ℝ) (hν : 0 < ν) (M : TM0.Machine (Fin b) (Fin N))
    (w : List (Fin b)) {v : VectorField 3} {q : ScalarField 3}
    (hv : Cylinder.ComparisonClass (fun t x => v t (Cylinder.join x))
      (fun t x => q t (Cylinder.join x)))
    (hNS : NavierStokes ν v q (force ν M w)) :
    ∀ t ≥ 0, (∀ x, v t x = velocity ν hν M w t x) ∧ (∀ x, q t x = 0) :=
  RoutingArray.velocity_unique (data M w) ν hν _ hv hNS

end VelocityDetection.MachineCylinder
end

end OAI
end

theorem solution : type_of% @OAI.VelocityDetection.MachineCylinder.unique_oai := @OAI.VelocityDetection.MachineCylinder.unique_oai
