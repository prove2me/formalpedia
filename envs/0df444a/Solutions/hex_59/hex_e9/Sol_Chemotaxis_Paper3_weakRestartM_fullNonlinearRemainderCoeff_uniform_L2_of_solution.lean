-- Prove2me | solution 1 for Chemotaxis.Paper3.weakRestartM_fullNonlinearRemainderCoeff_uniform_L2_of_solution
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:17:28.677218+00:00
-- url     : https://prove2.me/submissions/35c522ba-4282-46f2-a3f5-3f011296a473

import Definitions.hex_ba.hex_8b.Def_Chemotaxis_Paper2_IntervalDomainMPhysicalRestart
import Definitions.hex_90.hex_d3.Def_Chemotaxis_Paper2_IntervalMildSourceDecay
import Definitions.hex_bf.hex_fa.Def_Chemotaxis_Paper2_IntervalSpectralBasicLemmas
import Definitions.hex_cc.hex_9f.Def_Chemotaxis_Paper3_IntervalDomainFluxRemainderDerivative
import Definitions.hex_e0.hex_12.Def_Chemotaxis_Paper3_IntervalDomainL2ProductBounds
import Definitions.hex_b4.hex_a3.Def_Chemotaxis_Paper3_IntervalDomainLogisticRemainderCoeffs
import Definitions.hex_fc.hex_9a.Def_Chemotaxis_Paper3_IntervalDomainMWeakWindowNonlinearL2
import Definitions.hex_25.hex_56.Def_Chemotaxis_Paper3_IntervalDomainNonlinearStrongEstimate
import Definitions.hex_30.hex_72.Def_Chemotaxis_Paper3_IntervalDomainPhysicalFluxRemainder
import Definitions.hex_c9.hex_e7.Def_Chemotaxis_Paper3_IntervalDomainSensitivityDerivative
import Definitions.hex_bd.hex_2a.Def_Chemotaxis_Paper3_IntervalDomainWeakH2Algebra
import Mathlib
import Theorems.hex_3e.hex_17.Thm_Chemotaxis_Paper2_IntervalDomainM_solution_v_rawCoeff_ellipticM
import Theorems.hex_ae.hex_a0.Thm_Chemotaxis_Paper3_conjugateMildM_chemFlux_deriv_positiveTime_explicit

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.PDE
open Chemotaxis.Paper3
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.IntervalResolverWeakBounds
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The resolver coefficient equals the cosine coefficient of the actual
chemical slice for the faithful domain. -/
theorem solution_v_resolverCoeff_eqM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (k : ℕ) :
    (intervalNeumannResolverCoeff p (u t) k).re =
      cosineCoeffs (intervalDomainLift (v t)) k := by
  classical
  set Iv : ℝ := ∫ x in (0 : ℝ)..1,
    Real.cos ((k : ℝ) * Real.pi * x) * intervalDomainLift (v t) x with hIv
  set Is : ℝ := ∫ x in (0 : ℝ)..1,
    Real.cos ((k : ℝ) * Real.pi * x) *
      (p.ν * intervalDomainLift (u t) x ^ p.γ) with hIs
  set fac : ℝ := if k = 0 then (1 : ℝ) else 2 with hfac
  have hden_pos : 0 < p.μ + ((k : ℝ) * Real.pi) ^ 2 :=
    add_pos_of_pos_of_nonneg p.hμ (sq_nonneg _)
  have hB : (p.μ + ((k : ℝ) * Real.pi) ^ 2) * Iv = Is :=
    solution_v_rawCoeff_ellipticM hsol ht k
  have hres := intervalNeumannResolverCoeff_elliptic p (u t) k
  have hresRe :
      (p.μ + unitIntervalNeumannSpectrum.eigenvalue k) *
          (intervalNeumannResolverCoeff p (u t) k).re =
        (intervalNeumannResolverSourceCoeff p (u t) k).re := by
    have hcast :
        ((p.μ : ℂ) + (unitIntervalNeumannSpectrum.eigenvalue k : ℂ)) =
          (((p.μ + unitIntervalNeumannSpectrum.eigenvalue k : ℝ)) : ℂ) := by
      push_cast
      ring
    have hk := congrArg Complex.re hres
    rw [hcast, Complex.re_ofReal_mul] at hk
    exact hk
  have hlam : unitIntervalNeumannSpectrum.eigenvalue k =
      ((k : ℝ) * Real.pi) ^ 2 := by
    change (k : ℝ) ^ 2 * Real.pi ^ 2 = _
    ring
  rw [hlam] at hresRe
  rw [sourceCoeff_re_eq] at hresRe
  rw [cosineCoeffs_lift_eq]
  have hIvfac : (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) = fac * Is := by
    rw [show (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) =
      fac * ((p.μ + ((k : ℝ) * Real.pi) ^ 2) * Iv) by ring, hB]
  have hcancel : (p.μ + ((k : ℝ) * Real.pi) ^ 2) *
      (intervalNeumannResolverCoeff p (u t) k).re =
      (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) := by
    rw [hIvfac]
    rw [← hfac, ← hIs] at hresRe
    exact hresRe
  exact mul_left_cancel₀ (ne_of_gt hden_pos) hcancel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise resolver identification on the open spatial interval. -/
theorem solution_v_eq_resolver_pointwiseM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    intervalNeumannResolverR p (u t) ⟨x, Ioo_subset_Icc_self hx⟩ =
      intervalDomainLift (v t) x := by
  classical
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  obtain ⟨hC2v, hbc0, hbc1⟩ := (hreg.2.2.2.2.1 t ht).2
  obtain ⟨htend0, htend1⟩ := (hreg.2.2.2.1 t ht).2
  let F : ℝ → ℝ := liftRepr (v t)
  have hVcontOn : ContinuousOn (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) :=
    hC2v.continuousOn
  have hFcont : Continuous F := liftRepr_continuous hVcontOn
  have hFeqOn : ∀ y ∈ Icc (0 : ℝ) 1,
      F y = intervalDomainLift (v t) y := fun y hy => liftRepr_eq_on_Icc hy
  have hFcoeff : ∀ k,
      cosineCoeffs F k = cosineCoeffs (intervalDomainLift (v t)) k :=
    fun k => cosineCoeffs_liftRepr k
  have hFsum : Summable (fun n : ℤ => fourierCoeff (reflCircle F) n) :=
    fourierCoeff_reflCircle_summable_of_repr
      hFcont hC2v hFeqOn htend0 htend1 hbc0 hbc1
  have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hreg.2.2.2.2.1 t ht).1.1.continuousOn
  have hsrcL2 : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p (u t) k).re) ^ 2 := by
    simpa [intervalNeumannResolverSourceCoeff_zero, sub_zero] using
      resolverSourceCoeff_re_sq_summable_of_continuousOn p hUcont
  have hRsum := resolver_cosineSeries_summable_of_sourceL2 p hsrcL2 x
  have hinv : HasSum
      (fun k => unitIntervalCosineMode k x * cosineCoeffs F k) (F x) :=
    intervalCosine_hasSum_pointwise F hFcont hx hFsum
  have hterm : ∀ k : ℕ,
      unitIntervalCosineMode k x * cosineCoeffs F k =
        (intervalNeumannResolverCoeff p (u t) k).re *
          unitIntervalCosineMode k x := by
    intro k
    rw [hFcoeff k, ← solution_v_resolverCoeff_eqM hsol ht k]
    ring
  have hinv' : HasSum
      (fun k => (intervalNeumannResolverCoeff p (u t) k).re *
        unitIntervalCosineMode k x) (F x) := by
    refine hinv.congr_fun ?_
    intro k
    exact (hterm k).symm
  rw [show intervalNeumannResolverR p (u t) ⟨x, Ioo_subset_Icc_self hx⟩ =
      ∑' k : ℕ, (intervalNeumannResolverCoeff p (u t) k).re *
        unitIntervalCosineMode k x by simp only [intervalNeumannResolverR],
    hinv'.tsum_eq, hFeqOn x (Ioo_subset_Icc_self hx)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The chemical derivative agrees with the resolver gradient on the closed
unit interval; endpoint equality is the common Neumann value zero. -/
theorem solution_lift_v_deriv_eq_resolverGrad_IccM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x = resolverGradReal p (u t) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [(hsol.regularity.2.2.2.2.1 t ht).2.2.1]
    exact (Chemotaxis.Paper2.resolverGradReal_zero p (u t)).symm
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [(hsol.regularity.2.2.2.2.1 t ht).2.2.2]
      exact (Chemotaxis.Paper2.resolverGradReal_one p (u t)).symm
    · have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
        (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
      have hRderiv :=
        intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
          p hUcont hxIoo
      have hEq : intervalDomainLift (v t) =ᶠ[nhds x]
          fun z => intervalDomainLift (intervalNeumannResolverR p (u t)) z := by
        refine eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxIoo) ?_
        intro z hz
        have hzIcc := Ioo_subset_Icc_self hz
        simpa [intervalDomainLift, hzIcc] using
          (solution_v_eq_resolver_pointwiseM hsol ht hz).symm
      rw [hEq.deriv_eq, hRderiv.deriv]
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM chemFluxMLifted_uncurry_measurable)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_eq
    {a h r : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Icc (0 : ℝ) h) :
    classicalRestartTrajectoryM a h u r = u (a + r) := by
  funext x
  simp [classicalRestartTrajectoryM, restartTimeClamp_eq_self hr]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the physical restart rectangle, the classical general-`m` flux is the
resolver-based flux used by the faithful conjugate mild map. -/
theorem restartFluxM_eq_chemFluxMLifted_restartTrajectoryM
    {p : CM2Params} {T a h r y : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr : r ∈ Icc (0 : ℝ) h) (hy : y ∈ Icc (0 : ℝ) 1) :
    restartFluxM p a h u v r y =
      chemFluxMLifted p (classicalRestartTrajectoryM a h u r) y := by
  have ht : a + r ∈ Ioo (0 : ℝ) T := by
    constructor
    · linarith [hr.1]
    · exact lt_of_le_of_lt
        (by simpa [add_comm] using add_le_add_left hr.2 a) hahT
  have hgrad := solution_lift_v_deriv_eq_resolverGrad_IccM hsol ht hy
  have htraj : classicalRestartTrajectoryM a h u r = u (a + r) :=
    classicalRestartTrajectoryM_eq hr
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · have hzero := Chemotaxis.Paper2.resolverGradReal_zero p (u (a + r))
    unfold restartFluxM chemFluxMLifted
    rw [restartField_eq_physical hr (by constructor <;> norm_num),
      restartChemGrad_eq_deriv hsol ha hh hahT hr (by constructor <;> norm_num),
      hgrad, htraj, hzero]
    simp
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · have hzero := Chemotaxis.Paper2.resolverGradReal_one p (u (a + r))
      unfold restartFluxM chemFluxMLifted
      rw [restartField_eq_physical hr (by constructor <;> norm_num),
        restartChemGrad_eq_deriv hsol ha hh hahT hr (by constructor <;> norm_num),
        hgrad, htraj, hzero]
      simp
    · have hyIoo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy0, hy1⟩
      have hvalue := solution_v_eq_resolver_pointwiseM hsol ht hyIoo
      unfold restartFluxM chemFluxMLifted
      rw [restartField_eq_physical hr hy, restartField_eq_physical hr hy,
        restartChemGrad_eq_deriv hsol ha hh hahT hr hy, hgrad, htraj]
      simp only [intervalDomainLift, hy, dif_pos]
      rw [hvalue]
      simp [intervalDomainLift, hy]
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Filter Set Topology
open Chemotaxis.IntervalDomain (intervalMeasure intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel weightedHeatHessConst)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFlux_div_lipschitz_with_massLip chemFluxMLifted_abs_le_of_pos_slice
  chemFluxMLifted_uncurry_measurable chemFluxMLifted_integrable_of_pos_slice
  chemFluxMLifted_continuousOn_Icc_of_pos_slice chemFluxMLifted_endpoint_zero
  chemFluxMLifted_endpoint_one)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The already-explicit faithful mild Holder constant is nonnegative under
the natural parameter restrictions. -/
theorem conjugateMildMHolderConstant_nonneg
    (p : CM2Params) {M T theta tau : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (htheta0 : 0 < theta) (htheta1 : theta < 1) (htau : 0 < tau) :
    0 ≤ conjugateMildMHolderConstant p M T theta tau := by
  let base : ℝ := (2 : ℝ) ^ (1 - theta) * gradSmoothingConst ^ theta
  let CL : ℝ := M * (p.a + p.b * M ^ p.α)
  let CQ : ℝ := M ^ p.m * (Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ)))
  let gbase : ℝ := (2 : ℝ) ^ (1 - theta) *
    ((5 * Real.sqrt 2 / 2) ^ theta *
      heatGradientLinftyLinftyConstant ^ (1 - theta))
  let UB_L : ℝ := T ^ (-(theta / 2) + 1) / (-(theta / 2) + 1)
  let UB_Q : ℝ := T ^ (-((1 + theta) / 2) + 1) /
    (-((1 + theta) / 2) + 1)
  have hbase : 0 ≤ base := by
    dsimp [base]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg gradSmoothingConst_nonneg _)
  have hCL : 0 ≤ CL := by
    dsimp [CL]
    exact mul_nonneg hM
      (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg hM _)))
  have hCQ : 0 ≤ CQ := by
    dsimp [CQ]
    exact mul_nonneg (Real.rpow_nonneg hM _)
      (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num)
          (mul_nonneg p.hν.le (Real.rpow_nonneg hM _))))
  have hgbase : 0 ≤ gbase := by
    dsimp [gbase]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg heatGradientLinftyLinftyConstant_nonneg _))
  have hUBL : 0 ≤ UB_L := by
    dsimp [UB_L]
    exact div_nonneg (Real.rpow_nonneg hT _) (by linarith)
  have hUBQ : 0 ≤ UB_Q := by
    dsimp [UB_Q]
    exact div_nonneg (Real.rpow_nonneg hT _) (by linarith)
  unfold conjugateMildMHolderConstant
  dsimp only
  exact add_nonneg
    (add_nonneg
      (mul_nonneg (mul_nonneg hbase hM)
        (Real.rpow_nonneg htau.le _))
      (mul_nonneg (abs_nonneg _)
        (mul_nonneg (mul_nonneg hgbase hCQ) hUBQ)))
    (mul_nonneg (mul_nonneg hbase hCL) hUBL)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ChemFluxMPositiveTimeHolderConstant_nonneg
    (p : CM2Params) {c M T theta tau : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (htheta0 : 0 < theta) (hthetaHalf : theta < 1 / 2)
    (htau : 0 < tau) :
    0 ≤ paper3ChemFluxMPositiveTimeHolderConstant
      p c M T theta tau := by
  have htheta1 : theta < 1 := by linarith
  let Hu := conjugateMildMHolderConstant p M T theta tau
  let G := Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ))
  let Hg := (2 : ℝ) ^ (1 - theta) *
      Real.sqrt (∑' k : ℕ,
        (Chemotaxis.IntervalResolverWeakBounds.intervalNeumannResolverGradHolderWeight
          p theta k) ^ 2) * (2 * (p.ν * M ^ p.γ))
  let Lm := powerLip p.m c M
  let A := M ^ p.m
  have hHu : 0 ≤ Hu := by
    simpa [Hu] using conjugateMildMHolderConstant_nonneg
      p hM hT htheta0 htheta1 htau
  have hG : 0 ≤ G := by
    dsimp [G]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))
  have hHg : 0 ≤ Hg := by
    dsimp [Hg]
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))
  have hLm : 0 ≤ Lm := by
    dsimp [Lm]
    exact powerLip_nonneg p.hm hc hcM
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Real.rpow_nonneg hM _
  unfold paper3ChemFluxMPositiveTimeHolderConstant
  dsimp only
  exact add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg hLm hHu) hG)
      (mul_nonneg hA hHg))
    (mul_nonneg (mul_nonneg (mul_nonneg hA hG) p.hβ) hG)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ChemDuhamelMDerivPositiveTimeConstant_nonneg
    (p : CM2Params) {c M T theta tau : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hM : 0 ≤ M) (hT : 0 ≤ T)
    (htheta0 : 0 < theta) (hthetaHalf : theta < 1 / 2)
    (htau : 0 < tau) :
    0 ≤ paper3ChemDuhamelMDerivPositiveTimeConstant
      p c M T theta tau := by
  let CQ := M ^ p.m * (Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ)))
  let HQ := paper3ChemFluxMPositiveTimeHolderConstant
    p c M T theta (tau / 2)
  let Cmix := 5 * Real.sqrt 2 / 2
  let Clate := 2 * HQ * weightedHeatHessConst theta
  have hCQ : 0 ≤ CQ := by
    dsimp [CQ]
    exact mul_nonneg (Real.rpow_nonneg hM _)
      (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num)
          (mul_nonneg p.hν.le (Real.rpow_nonneg hM _))))
  have hHQ : 0 ≤ HQ := by
    simpa [HQ] using paper3ChemFluxMPositiveTimeHolderConstant_nonneg
      p hc hcM hM hT htheta0 hthetaHalf
        (by positivity : 0 < tau / 2)
  have hCmix : 0 ≤ Cmix := by dsimp [Cmix]; positivity
  have hClate : 0 ≤ Clate := by
    dsimp [Clate]
    exact mul_nonneg (mul_nonneg (by norm_num) hHQ)
      (Chemotaxis.IntervalNeumannFullKernel.weightedHeatHessConst_nonneg theta)
  unfold paper3ChemDuhamelMDerivPositiveTimeConstant
  dsimp only
  exact add_nonneg
    (mul_nonneg
      (mul_nonneg (mul_nonneg hCmix
        (Real.rpow_nonneg (by positivity : 0 ≤ tau / 2) _)) hCQ) hT)
    (mul_nonneg hClate
      (div_nonneg (Real.rpow_nonneg hT _) (by linarith)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3MildMDerivPositiveTimeConstant_nonneg
    (p : CM2Params) {c M T tau : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hM : 0 ≤ M)
    (hT : 0 ≤ T) (htau : 0 < tau) :
    0 ≤ paper3MildMDerivPositiveTimeConstant p c M T tau := by
  let Cchem := paper3ChemDuhamelMDerivPositiveTimeConstant
    p c M T (1 / 4) tau
  let Cinit := heatGradientLinftyLinftyConstant *
    tau ^ (-(1 / 2) : ℝ) * M
  let CL := M * (p.a + p.b * M ^ p.α)
  let Creact := heatGradientLinftyLinftyConstant *
    (2 * Real.sqrt T) * CL
  have hCchem : 0 ≤ Cchem := by
    simpa [Cchem] using paper3ChemDuhamelMDerivPositiveTimeConstant_nonneg
      p hc hcM hM hT (by norm_num) (by norm_num) htau
  have hCinit : 0 ≤ Cinit := by
    dsimp [Cinit]
    exact mul_nonneg
      (mul_nonneg heatGradientLinftyLinftyConstant_nonneg
        (Real.rpow_nonneg htau.le _)) hM
  have hCL : 0 ≤ CL := by
    dsimp [CL]
    exact mul_nonneg hM
      (add_nonneg p.ha (mul_nonneg p.hb (Real.rpow_nonneg hM _)))
  have hCreact : 0 ≤ Creact := by
    dsimp [Creact]
    exact mul_nonneg
      (mul_nonneg heatGradientLinftyLinftyConstant_nonneg
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg T))) hCL
  unfold paper3MildMDerivPositiveTimeConstant
  dsimp only
  exact add_nonneg (add_nonneg hCinit
    (mul_nonneg (abs_nonneg _) hCchem)) hCreact
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem paper3ChemFluxMDerivPositiveTimeConstant_nonneg
    (p : CM2Params) {c M T tau : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hM : 0 ≤ M)
    (hT : 0 ≤ T) (htau : 0 < tau) :
    0 ≤ paper3ChemFluxMDerivPositiveTimeConstant p c M T tau := by
  let CU := paper3MildMDerivPositiveTimeConstant p c M T tau
  let G0 := Real.sqrt (∑' k : ℕ,
      (Chemotaxis.PDE.intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ))
  let L0 := Chemotaxis.IntervalResolverWeakBounds.resolverWeakLapBound p M
  let Lm := powerLip p.m c M
  let A := M ^ p.m
  have hCU : 0 ≤ CU := by
    simpa [CU] using paper3MildMDerivPositiveTimeConstant_nonneg
      p hc hcM hM hT htau
  have hG0 : 0 ≤ G0 := by
    dsimp [G0]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))
  have hL0 : 0 ≤ L0 := by
    dsimp [L0, Chemotaxis.IntervalResolverWeakBounds.resolverWeakLapBound,
      Chemotaxis.IntervalResolverWeakBounds.resolverWeakValueBound]
    exact add_nonneg
      (mul_nonneg p.hμ.le
        (mul_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (by norm_num)
            (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))))
      (mul_nonneg p.hν.le (Real.rpow_nonneg hM _))
  have hLm : 0 ≤ Lm := by
    dsimp [Lm]
    exact powerLip_nonneg p.hm hc hcM
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Real.rpow_nonneg hM _
  unfold paper3ChemFluxMDerivPositiveTimeConstant
  dsimp only
  exact add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg hLm hCU) hG0)
      (mul_nonneg hA hL0))
    (mul_nonneg (mul_nonneg (mul_nonneg hA hG0) p.hβ) hG0)
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.PDE
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalResolverWeakBounds
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the closed interval, the chemical gradient of an `intervalDomainM`
solution is the exact sum of the resolved linear and nonlinear gradients. -/
theorem solution_lift_v_deriv_eq_signalGradientComponents_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (_heq : Paper3ConstantEquilibrium p uStar vStar)
    (H : IntervalSolutionSignalSplitData p uStar (u t))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x =
      paper3LinearSignalGradient p uStar (u t) x +
        paper3QuadraticSignalGradient p uStar (u t) x := by
  let xp : intervalDomainPoint := ⟨x, hx⟩
  have hvgrad := solution_lift_v_deriv_eq_resolverGrad_IccM hsol ht hx
  rw [resolverGradReal_eq p (u t) xp] at hvgrad
  have hsplit := paper3IntervalResolver_gradient_sub_eq_signalComponents
    p uStar (u t) H.linear_integrable H.remainder_integrable
    H.source_sq_summable H.equilibrium_source_sq_summable
    H.linear_source_sq_summable H.remainder_source_sq_summable xp
  have hconst := intervalNeumannResolverRGrad_const p uStar xp
  dsimp [xp] at hvgrad hsplit hconst
  linarith
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.IntervalMildSourceDecayEstimates
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalDomainM_source_contDiffOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContDiffOn ℝ 2 (fun x : ℝ => p.ν * intervalDomainLift (u t) x ^ p.γ)
      (Set.Icc (0 : ℝ) 1) := by
  have huC2 : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hne : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) x ≠ 0 := by
    intro x hx
    exact ne_of_gt (by
      simpa [intervalDomainLift, hx] using
        (hsol.u_pos_prime (x := (⟨x, hx⟩ : intervalDomainPoint)) ht.1 ht.2))
  have hpow : ContDiffOn ℝ 2
      (fun x : ℝ => intervalDomainLift (u t) x ^ p.γ)
      (Set.Icc (0 : ℝ) 1) := huC2.rpow_const_of_ne hne
  exact hpow.const_smul p.ν |>.congr (fun x _ => by rw [smul_eq_mul])
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalDomainM_source_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  simpa [intervalDomainLift, hx] using
    (hsol.u_pos_prime (x := (⟨x, hx⟩ : intervalDomainPoint)) ht.1 ht.2)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Both eliminated elliptic source components are genuine weak `H²_N`
profiles on every faithful general-`m` positive classical slice. -/
theorem paper3SignalSourceRegularity_of_classical_slice_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (_heq : Paper3ConstantEquilibrium p uStar vStar) :
    Nonempty
      (ResolvedSourceProfileRegularity
          (paper3IntervalEllipticLinearProfile p uStar (u t)) ×
        ResolvedSourceProfileRegularity
          (paper3IntervalEllipticRemainderProfile p uStar (u t))) := by
  let phi : ℝ → ℝ := paper3IntervalPerturbationProfile uStar (u t)
  let lin : ℝ → ℝ := paper3IntervalEllipticLinearProfile p uStar (u t)
  let src : ℝ → ℝ := fun x => p.ν * intervalDomainLift (u t) x ^ p.γ
  let eqSrc : ℝ → ℝ := fun _x => p.ν * uStar ^ p.γ
  let quad : ℝ → ℝ := paper3IntervalEllipticRemainderProfile p uStar (u t)
  have huC2 : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  obtain ⟨huN0, huN1⟩ := (hsol.regularity.2.2.2.1 t ht).1
  have hubc0 : deriv (intervalDomainLift (u t)) 0 = 0 :=
    (hsol.regularity.2.2.2.2.1 t ht).1.2.1
  have hubc1 : deriv (intervalDomainLift (u t)) 1 = 0 :=
    (hsol.regularity.2.2.2.2.1 t ht).1.2.2
  have hphiC2 : ContDiffOn ℝ 2 phi (Set.Icc (0 : ℝ) 1) := by
    exact huC2.sub contDiffOn_const
  have hlinC2 : ContDiffOn ℝ 2 lin (Set.Icc (0 : ℝ) 1) := by
    exact contDiffOn_const.mul (huC2.sub contDiffOn_const)
  have hlinDeriv : deriv lin = fun x =>
      (p.ν * paper3PowerDeriv p.γ uStar) *
        deriv (intervalDomainLift (u t)) x := by
    funext x
    change deriv (fun y =>
      (p.ν * paper3PowerDeriv p.γ uStar) *
        (intervalDomainLift (u t) y - uStar)) x = _
    rw [deriv_const_mul_field, deriv_sub_const]
  have hlinN0 : Filter.Tendsto (deriv lin)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    rw [hlinDeriv]
    simpa using tendsto_const_nhds.mul huN0
  have hlinN1 : Filter.Tendsto (deriv lin)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    rw [hlinDeriv]
    simpa using tendsto_const_nhds.mul huN1
  have hlinbc0 : deriv lin 0 = 0 := by
    rw [hlinDeriv]
    change (p.ν * paper3PowerDeriv p.γ uStar) *
      deriv (intervalDomainLift (u t)) 0 = 0
    rw [hubc0, mul_zero]
  have hlinbc1 : deriv lin 1 = 0 := by
    rw [hlinDeriv]
    change (p.ν * paper3PowerDeriv p.γ uStar) *
      deriv (intervalDomainLift (u t)) 1 = 0
    rw [hubc1, mul_zero]
  let HlinWeak : IntervalWeakH2Neumann lin :=
    intervalWeakH2Neumann_of_contDiffOn
      hlinC2 hlinN0 hlinN1 hlinbc0 hlinbc1
  have hlinCont : ContinuousOn lin (Set.Icc (0 : ℝ) 1) := hlinC2.continuousOn
  let Hlin : ResolvedSourceProfileRegularity lin :=
    resolvedSourceProfileRegularity_of_weakH2 HlinWeak hlinCont
  have hsrcC2 : ContDiffOn ℝ 2 src (Set.Icc (0 : ℝ) 1) := by
    simpa [src] using intervalDomainM_source_contDiffOn_Icc hsol ht
  have hsrcPos := intervalDomainM_source_pos_Icc hsol ht
  obtain ⟨hsrcN0, hsrcN1⟩ :=
    Chemotaxis.IntervalMildSourceDecay.powerSource_deriv_tendsto_endpoint_of_neumann
      huC2 hsrcPos huN0 huN1
  have hsrcbc0 : deriv src 0 = 0 := by
    simpa [src] using
      Chemotaxis.IntervalMildSourceDecay.powerSource_deriv_endpoint_eq_zero
        (p := p) hsrcPos (Or.inl rfl)
  have hsrcbc1 : deriv src 1 = 0 := by
    simpa [src] using
      Chemotaxis.IntervalMildSourceDecay.powerSource_deriv_endpoint_eq_zero
        (p := p) hsrcPos (Or.inr rfl)
  let HsrcWeak : IntervalWeakH2Neumann src :=
    intervalWeakH2Neumann_of_contDiffOn
      hsrcC2 hsrcN0 hsrcN1 hsrcbc0 hsrcbc1
  let HeqWeak : IntervalWeakH2Neumann eqSrc := intervalWeakH2Neumann_const _
  have hsrcInt : IntervalIntegrable src volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hsrcC2.continuousOn
  have heqInt : IntervalIntegrable eqSrc volume 0 1 :=
    intervalIntegrable_const
  have hlinInt : IntervalIntegrable lin volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hlinCont
  let HsrcMinusEq : IntervalWeakH2Neumann (fun x => src x - eqSrc x) :=
    Chemotaxis.Paper3.IntervalWeakH2Neumann.sub HsrcWeak HeqWeak hsrcInt heqInt
  let HquadRaw : IntervalWeakH2Neumann
      (fun x => (src x - eqSrc x) - lin x) :=
    Chemotaxis.Paper3.IntervalWeakH2Neumann.sub
      HsrcMinusEq HlinWeak (hsrcInt.sub heqInt) hlinInt
  have hquadEq : (fun x => (src x - eqSrc x) - lin x) = quad := by
    funext x
    dsimp [src, eqSrc, lin, quad, paper3IntervalEllipticLinearProfile,
      paper3IntervalPerturbationProfile, paper3IntervalEllipticRemainderProfile,
      paper3EllipticSourceRemainder, paper3PowerLinearizationRemainder]
    ring
  have HquadWeak : IntervalWeakH2Neumann quad := by
    rw [← hquadEq]
    exact HquadRaw
  have hquadCont : ContinuousOn quad (Set.Icc (0 : ℝ) 1) := by
    rw [← hquadEq]
    exact (hsrcC2.continuousOn.sub continuousOn_const).sub hlinCont
  let Hquad : ResolvedSourceProfileRegularity quad :=
    resolvedSourceProfileRegularity_of_weakH2 HquadWeak hquadCont
  exact ⟨⟨by simpa [lin] using Hlin, by simpa [quad] using Hquad⟩⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Exact physical resolver split data are automatic on every faithful
general-`m` positive classical slice. -/
theorem intervalSolutionSignalSplitData_of_classical_slice_generalM
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    IntervalSolutionSignalSplitData p uStar (u t) := by
  have huC2 : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1
  have huCont := huC2.continuousOn
  let lin : ℝ → ℝ := paper3IntervalEllipticLinearProfile p uStar (u t)
  let src : ℝ → ℝ := fun x => p.ν * intervalDomainLift (u t) x ^ p.γ
  let eqSrc : ℝ → ℝ := fun _x => p.ν * uStar ^ p.γ
  let quad : ℝ → ℝ := paper3IntervalEllipticRemainderProfile p uStar (u t)
  have hlinCont : ContinuousOn lin (Set.Icc (0 : ℝ) 1) := by
    dsimp [lin, paper3IntervalEllipticLinearProfile,
      paper3IntervalPerturbationProfile]
    exact continuousOn_const.mul (huCont.sub continuousOn_const)
  have hsrcCont : ContinuousOn src (Set.Icc (0 : ℝ) 1) := by
    simpa [src] using (intervalDomainM_source_contDiffOn_Icc hsol ht).continuousOn
  have hquadEq : (fun x => (src x - eqSrc x) - lin x) = quad := by
    funext x
    dsimp [src, eqSrc, lin, quad, paper3IntervalEllipticLinearProfile,
      paper3IntervalPerturbationProfile, paper3IntervalEllipticRemainderProfile,
      paper3EllipticSourceRemainder, paper3PowerLinearizationRemainder]
    ring
  have hquadCont : ContinuousOn quad (Set.Icc (0 : ℝ) 1) := by
    rw [← hquadEq]
    exact (hsrcCont.sub continuousOn_const).sub hlinCont
  have hlinLp : MemLp lin 2 (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hlinCont
  have hquadLp : MemLp quad 2 (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hquadCont
  have hlinSum :=
    (Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hlinLp).1
  have hquadSum :=
    (Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hquadLp).1
  let srcEq : ℝ → ℝ := fun x =>
    p.ν * intervalDomainLift (fun _ : intervalDomainPoint => uStar) x ^ p.γ
  have hconstCont : ContinuousOn
      (intervalDomainLift (fun _ : intervalDomainPoint => uStar))
      (Set.Icc (0 : ℝ) 1) := by
    have hc : ContinuousOn (fun _x : ℝ => uStar)
        (Set.Icc (0 : ℝ) 1) := continuousOn_const
    refine hc.congr ?_
    intro x hx
    simp [intervalDomainLift, hx]
  have hsrcEqCont : ContinuousOn srcEq (Set.Icc (0 : ℝ) 1) := by
    dsimp [srcEq]
    exact continuousOn_const.mul
      (hconstCont.rpow_const (fun _ _ => Or.inr p.hγ.le))
  have hsrcLp : MemLp src 2 (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hsrcCont
  have hsrcEqLp : MemLp srcEq 2 (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hsrcEqCont
  have hsrcSum :=
    (Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hsrcLp).1
  have hsrcEqSum :=
    (Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp hsrcEqLp).1
  refine
    { linear_integrable := by
        apply ContinuousOn.intervalIntegrable
        simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hlinCont
      remainder_integrable := by
        apply ContinuousOn.intervalIntegrable
        simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hquadCont
      source_sq_summable := by
        refine hsrcSum.congr (fun k => ?_)
        rw [show (Chemotaxis.PDE.intervalNeumannResolverSourceCoeff p (u t) k).re =
            cosineCoeffs src k by
          simp only [Chemotaxis.PDE.intervalNeumannResolverSourceCoeff,
            Complex.ofReal_re, cosineCoeffs, src]]
      equilibrium_source_sq_summable := by
        refine hsrcEqSum.congr (fun k => ?_)
        rw [show (Chemotaxis.PDE.intervalNeumannResolverSourceCoeff p
            (fun _ : intervalDomainPoint => uStar) k).re = cosineCoeffs srcEq k by
          simp only [Chemotaxis.PDE.intervalNeumannResolverSourceCoeff,
            Complex.ofReal_re, cosineCoeffs, srcEq]]
      linear_source_sq_summable := by
        simpa [paper3LinearEllipticSourceCoeffReal, lin] using hlinSum
      remainder_source_sq_summable := by
        simpa [paper3QuadraticEllipticSourceCoeffReal, quad] using hquadSum }
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalConjugateCosineSeries
open Chemotaxis.IntervalPicardLimitCoeffConv
open Chemotaxis.IntervalDomainResolverStrictPos
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The eliminated linear signal flux realizes the paper-faithful general-`m`
chemotaxis correction in the full modal growth rate.  Unlike the legacy
wrapper, this identity does not specialize the population exponent to one. -/
theorem paper3LinearChemFlux_mode_eq_growthCorrection_generalM
    (p : CM2Params)
    {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ)
    (hUcont : ContinuousOn (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1))
    (hsource_lin : Summable fun n : ℕ =>
      (paper3LinearEllipticSourceCoeffReal p uStar (u t) n) ^ 2) :
    -p.χ₀ * (((k : ℝ) * Real.pi) *
        intervalSineInner
          (fun x =>
            uStar ^ p.m * paper3SensitivityFactor p.β vStar *
              paper3LinearSignalGradient p uStar (u t) x) k) =
      (unitIntervalCosineEigenvalue k +
          unitIntervalLinearizedGrowth p uStar vStar k + p.a * p.α) *
        paper3PerturbationCoeffM u uStar t k := by
  rw [intervalSineInner_const_mul_p3]
  unfold paper3LinearSignalGradient
  rw [intervalSineInner_paper3ResolvedSourceGradient p hsource_lin k]
  rw [paper3LinearEllipticSourceCoeffReal_eq_perturbationCoeffM
    p uStar u t k hUcont]
  simp only [paper3SensitivityFactor]
  have hu : 0 < uStar := heq.u_pos
  have hvbase : 0 < 1 + vStar := by linarith [heq.v_nonneg]
  have hmu : 0 < p.μ + unitIntervalNeumannSpectrum.eigenvalue k :=
    intervalNeumannResolver_denom_pos p k
  have hpowU :
      uStar ^ p.m * uStar ^ (p.γ - 1) =
        uStar ^ (p.m + p.γ - 1) := by
    rw [← Real.rpow_add hu]
    congr 1
    ring
  have hpowV :
      (1 + vStar) ^ (-p.β) = 1 / (1 + vStar) ^ p.β := by
    simpa [one_div] using Real.rpow_neg hvbase.le p.β
  simp only [unitIntervalLinearizedGrowth, sigma,
    unitIntervalCosineEigenvalue, unitIntervalNeumannSpectrum,
    paper3PowerDeriv, intervalNeumannResolverGradWeight]
  rw [hpowV]
  field_simp [ne_of_gt hmu, ne_of_gt (Real.rpow_pos_of_pos hvbase p.β)]
  ring_nf at hpowU ⊢
  have hcombine :
      uStar ^ p.m * p.γ * uStar ^ (-1 + p.γ) =
        p.γ * uStar ^ (-1 + p.γ + p.m) := by
    calc
      uStar ^ p.m * p.γ * uStar ^ (-1 + p.γ) =
          p.γ * (uStar ^ p.m * uStar ^ (-1 + p.γ)) := by ring
      _ = p.γ * uStar ^ (-1 + p.γ + p.m) := by rw [hpowU]
  rw [hcombine]
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.PDE
open Chemotaxis.PDE.SectorialOperator
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalConjugateCosineSeries
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- After subtracting the paper-faithful general-`m` linear multiplier, the
chemotaxis modal remainder is exactly the divergence coefficient of the
physical general-`m` flux remainder. -/
theorem paper3ChemotaxisRemainderCoeffM_eq_fluxRemainder_generalM
    (p : CM2Params)
    {uStar vStar : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (u v : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (k : ℕ)
    (hUcont : ContinuousOn (intervalDomainLift (u t))
      (Set.Icc (0 : ℝ) 1))
    (hsource_lin : Summable fun n : ℕ =>
      (paper3LinearEllipticSourceCoeffReal p uStar (u t) n) ^ 2)
    (hflux : IntervalIntegrable (intervalFluxM p (u t) (v t)) volume 0 1)
    (hlinear : IntervalIntegrable
      (paper3LinearChemFluxProfile p uStar vStar (u t)) volume 0 1) :
    paper3ChemotaxisRemainderCoeffM
        p uStar vStar u v t k =
      -p.χ₀ * (((k : ℝ) * Real.pi) *
        intervalSineInner
          (paper3ChemFluxRemainderProfileM
            p uStar vStar (u t) (v t)) k) := by
  have hlinMode := paper3LinearChemFlux_mode_eq_growthCorrection_generalM
    p heq u t k hUcont hsource_lin
  unfold paper3ChemotaxisRemainderCoeffM
  rw [← hlinMode]
  unfold paper3ChemFluxRemainderProfileM
  rw [intervalSineInner_sub_p3 k hflux hlinear]
  unfold paper3LinearChemFluxProfile
  ring
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Set Real
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalDomain
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Along a faithful `intervalDomainM` classical solution, the exact
three-term expansion uses the resolved physical gradient split. -/
theorem solution_paper3ChemFluxRemainderProfileM_eq_threeTerms_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    paper3ChemFluxRemainderProfileM
        p uStar vStar (u t) (v t) x =
      (((intervalDomainLift (u t) x) ^ p.m - uStar ^ p.m) *
          paper3SensitivityFactor p.β vStar *
            paper3LinearSignalGradient p uStar (u t) x) +
      ((intervalDomainLift (u t) x) ^ p.m *
          paper3SensitivityFactor p.β vStar *
            paper3QuadraticSignalGradient p uStar (u t) x) +
      ((intervalDomainLift (u t) x) ^ p.m *
          (paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
            paper3SensitivityFactor p.β vStar) *
          deriv (intervalDomainLift (v t)) x) := by
  have hv_nonneg : 0 ≤ intervalDomainLift (v t) x := by
    simpa [intervalDomainLift, hx] using
      (hsol.v_nonneg (t := t)
        (x := (⟨x, hx⟩ : intervalDomainPoint)) ht.1 ht.2)
  rw [paper3ChemFluxRemainderProfileM_eq_eliminated
    p uStar vStar (u t) (v t) hx hv_nonneg]
  apply paper3EliminatedFluxRemainder_eq
  exact solution_lift_v_deriv_eq_signalGradientComponents_generalM
    hsol ht heq Hsplit hx
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalNeumannFullKernel
open scoped Topology
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On an interior positive-time slice of a faithful `intervalDomainM`
solution, the physical chemotaxis flux remainder has the exact seven-term
Route-A derivative.  The first derivative factor is the chain-rule value
`m u^(m-1) u_x`; strict positivity of the classical slice handles arbitrary
positive real `m` without a spurious `m = 1` restriction. -/
theorem solution_paper3ChemFluxRemainderProfileM_hasDerivAt_fluxExpansion_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    (Hlin : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar (u t)))
    (Hquad : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticRemainderProfile p uStar (u t)))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t))
      (paper3EliminatedFluxRemainderDerivativeValue
        (uStar ^ p.m) (paper3SensitivityFactor p.β vStar)
        ((intervalDomainLift (u t) x) ^ p.m - uStar ^ p.m)
        (p.m * (intervalDomainLift (u t) x) ^ (p.m - 1) *
          deriv (intervalDomainLift (u t)) x)
        (paper3LinearSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x)
        (paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3QuadraticSignalLaplacian p uStar (u t) x)
        (paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
          paper3SensitivityFactor p.β vStar)
        (paper3SensitivityDerivativeValue p.β
          (intervalDomainLift (v t) x)
          (deriv (intervalDomainLift (v t)) x))
        (paper3LinearSignalGradient p uStar (u t) x +
          paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x +
          paper3QuadraticSignalLaplacian p uStar (u t) x)) x := by
  let wpow : ℝ → ℝ := fun y =>
    (intervalDomainLift (u t) y) ^ p.m - uStar ^ p.m
  let z1x : ℝ → ℝ := paper3LinearSignalGradient p uStar (u t)
  let z2x : ℝ → ℝ := paper3QuadraticSignalGradient p uStar (u t)
  let q : ℝ → ℝ := fun y =>
    paper3SensitivityFactor p.β (intervalDomainLift (v t) y)
  let zx : ℝ → ℝ := fun y => z1x y + z2x y
  let three : ℝ → ℝ :=
    paper3EliminatedFluxRemainderThreeTermProfile (uStar ^ p.m)
      (paper3SensitivityFactor p.β vStar) wpow z1x z2x q zx
  have hC2u : ContDiffOn ℝ 2 (intervalDomainLift (u t))
      (Set.Ioo (0 : ℝ) 1) := (hsol.regularity.1 t ht).1
  have hC2v : ContDiffOn ℝ 2 (intervalDomainLift (v t))
      (Set.Ioo (0 : ℝ) 1) := (hsol.regularity.1 t ht).2
  have huDiff : DifferentiableAt ℝ (intervalDomainLift (u t)) x :=
    (hC2u.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hx)
  have hvDiff : DifferentiableAt ℝ (intervalDomainLift (v t)) x :=
    (hC2v.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hx)
  have hu_pos : 0 < intervalDomainLift (u t) x := by
    simpa [intervalDomainLift, Set.Ioo_subset_Icc_self hx] using
      hsol.u_pos_prime
        (x := (⟨x, Set.Ioo_subset_Icc_self hx⟩ : intervalDomainPoint))
        ht.1 ht.2
  have hpow : HasDerivAt
      (fun y => (intervalDomainLift (u t) y) ^ p.m)
      (p.m * (intervalDomainLift (u t) x) ^ (p.m - 1) *
        deriv (intervalDomainLift (u t)) x) x := by
    exact (Real.hasDerivAt_rpow_const
      (x := intervalDomainLift (u t) x) (p := p.m)
      (Or.inl hu_pos.ne')).comp x huDiff.hasDerivAt
  have hwpow : HasDerivAt wpow
      (p.m * (intervalDomainLift (u t) x) ^ (p.m - 1) *
        deriv (intervalDomainLift (u t)) x) x := by
    simpa [wpow] using hpow.sub_const (uStar ^ p.m)
  have hz1 := paper3LinearSignalGradient_hasDerivAt_laplacian
    p uStar (u t) Hlin hx
  have hz2 := paper3QuadraticSignalGradient_hasDerivAt_laplacian
    p uStar (u t) Hquad hx
  have hv_nonneg : 0 ≤ intervalDomainLift (v t) x :=
    lift_v_nonneg_Icc hsol ht.1 ht.2 x (Set.Ioo_subset_Icc_self hx)
  have hq := paper3SensitivityFactor_comp_hasDerivAt
    (beta := p.β) hvDiff.hasDerivAt (by linarith)
      (rfl : intervalDomainLift (v t) x = intervalDomainLift (v t) x)
  have hthree : HasDerivAt three
      (paper3EliminatedFluxRemainderDerivativeValue
        (uStar ^ p.m) (paper3SensitivityFactor p.β vStar)
        ((intervalDomainLift (u t) x) ^ p.m - uStar ^ p.m)
        (p.m * (intervalDomainLift (u t) x) ^ (p.m - 1) *
          deriv (intervalDomainLift (u t)) x)
        (paper3LinearSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x)
        (paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3QuadraticSignalLaplacian p uStar (u t) x)
        (paper3SensitivityFactor p.β (intervalDomainLift (v t) x) -
          paper3SensitivityFactor p.β vStar)
        (paper3SensitivityDerivativeValue p.β
          (intervalDomainLift (v t) x)
          (deriv (intervalDomainLift (v t)) x))
        (paper3LinearSignalGradient p uStar (u t) x +
          paper3QuadraticSignalGradient p uStar (u t) x)
        (paper3LinearSignalLaplacian p uStar (u t) x +
          paper3QuadraticSignalLaplacian p uStar (u t) x)) x := by
    apply paper3EliminatedFluxRemainderThreeTermProfile_hasDerivAt
      hwpow hz1 hz2 hq (hz1.add hz2)
    all_goals rfl
  have heqOn : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t) y =
        three y := by
    intro y hy
    have hphys := solution_paper3ChemFluxRemainderProfileM_eq_threeTerms_generalM
      hsol ht heq Hsplit (Set.Ioo_subset_Icc_self hy)
    have hgrad := solution_lift_v_deriv_eq_signalGradientComponents_generalM
      hsol ht heq Hsplit (Set.Ioo_subset_Icc_self hy)
    dsimp [three, paper3EliminatedFluxRemainderThreeTermProfile,
      wpow, z1x, z2x, q, zx]
    rw [hphys, hgrad]
    ring
  have hevent :
      paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t) =ᶠ[𝓝 x]
        three := by
    refine Filter.eventuallyEq_of_mem
      (IsOpen.mem_nhds isOpen_Ioo hx) ?_
    intro y hy
    exact heqOn y hy
  exact hthree.congr_of_eventuallyEq hevent
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Modal identification of the faithful general-`m` Route-A remainder with
the cosine coefficient of its physical differentiated flux. -/
theorem paper3ChemotaxisRemainderCoeffM_eq_fluxExpansion_cosine_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (Hsplit : IntervalSolutionSignalSplitData p uStar (u t))
    (Hlin : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar (u t)))
    (Hquad : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticRemainderProfile p uStar (u t)))
    (hderivInt : IntervalIntegrable
      (deriv (paper3ChemFluxRemainderProfileM
        p uStar vStar (u t) (v t))) volume 0 1)
    (k : ℕ) :
    paper3ChemotaxisRemainderCoeffM p uStar vStar u v t k =
      cosineCoeffs (fun x => -p.χ₀ *
        deriv (paper3ChemFluxRemainderProfileM
          p uStar vStar (u t) (v t)) x) k := by
  let g : ℝ → ℝ :=
    paper3ChemFluxRemainderProfileM p uStar vStar (u t) (v t)
  have hfluxCont : ContinuousOn (intervalFluxM p (u t) (v t))
      (Set.Icc (0 : ℝ) 1) :=
    (fluxM_contDiffOn_Icc hsol ht.1 ht.2).continuousOn
  have hlinGradCont := paper3LinearSignalGradient_continuous
    p uStar (u t) Hlin
  have hlinearCont : ContinuousOn
      (paper3LinearChemFluxProfile p uStar vStar (u t))
      (Set.Icc (0 : ℝ) 1) := by
    unfold paper3LinearChemFluxProfile
    fun_prop
  have hgCont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    exact hfluxCont.sub hlinearCont
  have hfluxInt : IntervalIntegrable
      (intervalFluxM p (u t) (v t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hfluxCont
  have hlinearInt : IntervalIntegrable
      (paper3LinearChemFluxProfile p uStar vStar (u t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hlinearCont
  obtain ⟨hflux0, hflux1⟩ := fluxM_endpoint_zero hsol ht.1 ht.2
  have hlin0 : paper3LinearChemFluxProfile p uStar vStar (u t) 0 = 0 := by
    simp [paper3LinearChemFluxProfile, paper3LinearSignalGradient]
  have hlin1 : paper3LinearChemFluxProfile p uStar vStar (u t) 1 = 0 := by
    simp [paper3LinearChemFluxProfile, paper3LinearSignalGradient]
  have hg0 : g 0 = 0 := by
    dsimp [g, paper3ChemFluxRemainderProfileM]
    rw [hflux0, hlin0, zero_sub]
    norm_num
  have hg1 : g 1 = 0 := by
    dsimp [g, paper3ChemFluxRemainderProfileM]
    rw [hflux1, hlin1, zero_sub]
    norm_num
  have hgd : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (deriv g x) x := by
    intro x hx
    have h :=
      solution_paper3ChemFluxRemainderProfileM_hasDerivAt_fluxExpansion_generalM
        hsol ht heq Hsplit Hlin Hquad hx
    exact h.congr_deriv h.deriv.symm
  have hfreq :=
    Chemotaxis.Paper2.BFormPositiveDatumNegPart.freq_sineInner_eq_cosineCoeffs_deriv
      (g := g) (s_g := (∅ : Set ℝ)) Set.countable_empty hgCont
      (by simpa using hgd) hderivInt hg0 hg1 k
  have hchem := paper3ChemotaxisRemainderCoeffM_eq_fluxRemainder_generalM
    p heq u v t k
    ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
    Hsplit.linear_source_sq_summable hfluxInt hlinearInt
  have hscale := cosineCoeffs_const_mul_of_intervalIntegrable
    (-p.χ₀) k hderivInt
  dsimp [g] at hfreq
  rw [hchem, hfreq, ← hscale]
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalIntegrable_congr_Ioo_generalM
    {f g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (heq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = g x) :
    IntervalIntegrable f volume 0 1 := by
  refine hg.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hrestrict : volume.restrict (Set.Ioc (0 : ℝ) 1) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm
  rw [hrestrict]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (heq x hx).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Once the linear signal laplacian is in `L²`, the exact physical
general-`m` flux remainder has an interval-integrable derivative. -/
theorem paper3ChemFluxRemainder_deriv_intervalIntegrable_generalM
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (Hlin : ResolvedSourceProfileRegularity
      (paper3IntervalEllipticLinearProfile p uStar (u t)))
    (hz1xx : MemLp (paper3LinearSignalLaplacian p uStar (u t)) 2
      (intervalMeasure 1)) :
    IntervalIntegrable
      (deriv (paper3ChemFluxRemainderProfileM
        p uStar vStar (u t) (v t))) volume 0 1 := by
  let z1xx : ℝ → ℝ := paper3LinearSignalLaplacian p uStar (u t)
  let c : ℝ := uStar ^ p.m * paper3SensitivityFactor p.β vStar
  let linFlux : ℝ → ℝ := paper3LinearChemFluxProfile p uStar vStar (u t)
  let fullFlux : ℝ → ℝ := intervalFluxM p (u t) (v t)
  have hfullInt : IntervalIntegrable (deriv fullFlux) volume 0 1 := by
    simpa [fullFlux] using
      deriv_fluxM_intervalIntegrable hsol ht.1 ht.2
  have hz1Int : IntervalIntegrable z1xx volume 0 1 := by
    simpa [z1xx] using
      Chemotaxis.Paper3.MemLp.intervalIntegrable_two_unit hz1xx
  have hlinModelInt : IntervalIntegrable (fun x => c * z1xx x) volume 0 1 :=
    hz1Int.const_mul c
  have hlinHas : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt linFlux (c * z1xx x) x := by
    intro x hx
    have hz := paper3LinearSignalGradient_hasDerivAt_laplacian
      p uStar (u t) Hlin hx
    have hscaled := hz.const_mul c
    change HasDerivAt
      (fun y => uStar ^ p.m * paper3SensitivityFactor p.β vStar *
        paper3LinearSignalGradient p uStar (u t) y)
      (c * z1xx x) x
    simpa [c, z1xx] using hscaled
  have hlinInt : IntervalIntegrable (deriv linFlux) volume 0 1 :=
    intervalIntegrable_congr_Ioo_generalM hlinModelInt
      (fun x hx => (hlinHas x hx).deriv)
  have hmodelInt : IntervalIntegrable
      (fun x => deriv fullFlux x - deriv linFlux x) volume 0 1 :=
    hfullInt.sub hlinInt
  apply intervalIntegrable_congr_Ioo_generalM hmodelInt
  intro x hx
  have hfullDiff : DifferentiableAt ℝ fullFlux x := by
    have hC1 := fluxM_contDiffOn_Icc hsol ht.1 ht.2
    exact (hC1.differentiableOn (by norm_num)).differentiableAt
      (Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Ioo hx)
        Set.Ioo_subset_Icc_self)
  have hrem := hfullDiff.hasDerivAt.sub (hlinHas x hx)
  have hlinDeriv := (hlinHas x hx).deriv
  rw [hlinDeriv]
  exact hrem.deriv
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted)
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.SectorialOperator
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The restarted initial slice is bounded by the fixed cone ceiling. -/
theorem IntervalDomainMWeakSupRestartWindowData.initial_lift_bound
    {p : CM2Params} {uStar T delta : ℝ}
    {u : ℝ → intervalDomainPoint → ℝ}
    (D : IntervalDomainMWeakSupRestartWindowData p uStar T delta u)
    (huStar : 0 < uStar) (hdeltaStar : delta ≤ uStar / 16) :
    ∀ y, |intervalDomainLift (u D.a) y| ≤ D.mild.M := by
  intro y
  have hT : 0 < T := by linarith [D.a_pos, D.a_lt_half]
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · let x : intervalDomainPoint := ⟨y, hy⟩
    have hclose := D.close 0 le_rfl hT.le x
    have hzero : D.mild.u 0 x = u D.a x := by
      rw [D.mild_u]
      simpa using congrFun (classicalRestartTrajectoryM_eq
        (a := D.a) (h := T) (u := u) ⟨le_rfl, hT.le⟩) x
    rw [hzero] at hclose
    have huabs : |u D.a x| ≤ 3 * uStar / 2 := by
      have htri : |u D.a x| ≤ |u D.a x - uStar| + |uStar| := by
        calc
          |u D.a x| = |(u D.a x - uStar) + uStar| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [abs_of_pos huStar] at htri
      exact htri.trans (by linarith)
    rw [D.mild_M]
    simpa [intervalDomainLift, hy, intervalDomainMWeakSupConeCeiling] using huabs
  · rw [D.mild_M]
    simp [intervalDomainLift, hy,
      (show 0 ≤ intervalDomainMWeakSupConeCeiling uStar by
        dsimp [intervalDomainMWeakSupConeCeiling]; linarith)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The restarted initial lift is measurable because the restart occurs at a
strictly positive classical time. -/
theorem IntervalDomainMWeakSupRestartWindowData.initial_lift_measurable_of_solution
    {p : CM2Params} {uStar T delta H : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (D : IntervalDomainMWeakSupRestartWindowData p uStar T delta u)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p H u v)
    (haH : D.a < H) :
    AEStronglyMeasurable (intervalDomainLift (u D.a))
      (intervalMeasure 1) := by
  have hcont : Continuous (u D.a) :=
    solutionSlice_continuous hsol ⟨D.a_pos, haH⟩
  exact (Chemotaxis.IntervalMildPicardThreshold.intervalDomainLift_measurable_of_continuous_prime
    hcont).aestronglyMeasurable
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the physical restart strip the derivative of the faithful flux agrees
with the derivative of the eliminated weak-map flux. -/
theorem weakRestartM_actualFlux_deriv_eq_chemFlux_deriv_of_solution
    {p : CM2Params} {uStar T delta r x H : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (D : IntervalDomainMWeakSupRestartWindowData p uStar T delta u)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p H u v)
    (haTH : D.a + T < H)
    (hr : r ∈ Set.Icc (0 : ℝ) T) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (intervalFluxM p (u (D.a + r)) (v (D.a + r))) x =
      deriv (chemFluxMLifted p (D.mild.u r)) x := by
  have hT : 0 < T := by linarith [D.a_pos, D.a_lt_half]
  have heqOn : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      intervalFluxM p (u (D.a + r)) (v (D.a + r)) y =
        chemFluxMLifted p (D.mild.u r) y := by
    intro y hy
    have hphys := restartFluxM_eq_physical hsol
      D.a_pos hT.le haTH hr (Set.Ioo_subset_Icc_self hy)
    have helim := restartFluxM_eq_chemFluxMLifted_restartTrajectoryM
      hsol D.a_pos hT.le haTH hr (Set.Ioo_subset_Icc_self hy)
    rw [← D.mild_u] at helim
    exact hphys.symm.trans helim
  have hev : intervalFluxM p (u (D.a + r)) (v (D.a + r)) =ᶠ[𝓝 x]
      chemFluxMLifted p (D.mild.u r) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) heqOn
  exact hev.deriv_eq
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted)
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.SectorialOperator
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {uStar vStar T delta r H : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (D : IntervalDomainMWeakSupRestartWindowData p uStar T delta u)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p H u v)
    (haTH : D.a + T < H)
    (hdelta : 0 ≤ delta) (hdeltaStar : delta ≤ uStar / 16)
    (hdeltaOne : 4 * delta ≤ 1)
    (hr : r ∈ Set.Ioo (T / 2) T) :
    Summable (fun n : ℕ =>
      ‖((paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v (D.a + r) n : ℝ) : ℂ)‖ ^ 2) ∧
      coeffL2Norm (fun n =>
        ((paper3FullModeNonlinearRemainderCoeffM
          p uStar vStar u v (D.a + r) n : ℝ) : ℂ)) ≤
        paper3WeakWindowNonlinearL2ConstantGeneralM p uStar vStar T heq := by
  let ccone := intervalDomainMWeakSupConeFloor uStar
  let Mcone := intervalDomainMWeakSupConeCeiling uStar
  let Cflux := paper3ChemFluxMDerivPositiveTimeConstant
    p ccone Mcone T (T / 2)
  let Csignal := paper3UniformSignalStrongConstant p uStar heq.u_pos
  let qlin := uStar ^ p.m * paper3SensitivityFactor p.β vStar
  let Kchem := |p.χ₀| * (Cflux + |qlin| * Csignal)
  let Klog := paper3UniformLogisticTaylorConstant p heq
  have hT : 0 < T := by linarith [D.a_pos, D.a_lt_half]
  have hrIcc : r ∈ Set.Icc (0 : ℝ) T :=
    ⟨(by linarith [hr.1]), hr.2.le⟩
  have ht : D.a + r ∈ Set.Ioo (0 : ℝ) H := by
    constructor
    · linarith [D.a_pos, hr.1]
    · exact lt_of_le_of_lt (by linarith [hr.2]) haTH
  have hu0Bound := D.initial_lift_bound heq.u_pos hdeltaStar
  have hu0Meas := D.initial_lift_measurable_of_solution hsol
    (by linarith [haTH, hT])
  have hfluxBound : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |deriv (intervalFluxM p (u (D.a + r)) (v (D.a + r))) x| ≤
        Cflux := by
    intro x hx
    rw [weakRestartM_actualFlux_deriv_eq_chemFlux_deriv_of_solution
      D hsol haTH hrIcc hx]
    have h := conjugateMildM_chemFlux_deriv_positiveTime_explicit
      D.mild hu0Bound hu0Meas (by linarith : 0 < T / 2)
        r hr.1.le (by rw [D.mild_T]; exact hr.2.le) x hx
    simpa [Cflux, D.mild_c, D.mild_M, D.mild_T, ccone, Mcone] using h
  have hclose : ∀ x : intervalDomainPoint,
      |u (D.a + r) x - uStar| ≤ 4 * delta := by
    have hmildEq := congrFun (D.mild_u) r
    have htrajEq := classicalRestartTrajectoryM_eq
      (a := D.a) (h := T) (u := u) hrIcc
    intro x
    have hc := D.close r (by linarith [hr.1]) hr.2.le x
    rw [hmildEq, htrajEq] at hc
    exact hc
  have huNear : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u (D.a + r)) x ∈
        Set.Icc (uStar / 2) (3 * uStar / 2) := by
    intro x hx
    have hc := hclose ⟨x, hx⟩
    have hsmall : |u (D.a + r) ⟨x, hx⟩ - uStar| ≤ uStar / 4 :=
      hc.trans (by linarith)
    simp only [intervalDomainLift, hx, dif_pos]
    exact ⟨by linarith [neg_le_of_abs_le hsmall],
      by linarith [le_of_abs_le hsmall]⟩
  have hphiSup : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3IntervalPerturbationProfile uStar (u (D.a + r)) x| ≤ 1 := by
    intro x hx
    simpa [paper3IntervalPerturbationProfile, intervalDomainLift, hx] using
      (hclose ⟨x, hx⟩).trans hdeltaOne
  have hphiCont : ContinuousOn
      (paper3IntervalPerturbationProfile uStar (u (D.a + r)))
      (Set.Icc (0 : ℝ) 1) := by
    exact ((hsol.regularity.2.2.2.2.1 (D.a + r) ht).1.1.continuousOn).sub
      continuousOn_const
  have hphi : MemLp
      (paper3IntervalPerturbationProfile uStar (u (D.a + r))) 2
      (intervalMeasure 1) :=
    BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hphiCont
  have hphiL2 : intervalL2Size
      (paper3IntervalPerturbationProfile uStar (u (D.a + r))) ≤ 1 :=
    intervalL2Size_le_of_pointwise_abs_bound (by norm_num) hphi
      (fun x hx => hphiSup x (Set.Ioo_subset_Icc_self hx))
  have hphiInt : IntervalIntegrable
      (paper3IntervalPerturbationProfile uStar (u (D.a + r))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hphiCont
  rcases paper3SignalSourceRegularity_of_classical_slice_generalM hsol ht heq with
    ⟨⟨Hlin, Hquad⟩⟩
  let Hsplit := intervalSolutionSignalSplitData_of_classical_slice_generalM
    (p := p) (uStar := uStar) hsol ht
  have hsignal := paper3SignalComponents_strong_bounds_uniform
    p heq.u_pos (by norm_num : (0 : ℝ) ≤ 1) (u (D.a + r)) huNear hphi
      Hlin.profile_aestronglyMeasurable Hquad.profile_aestronglyMeasurable
      hphiSup hphiL2
  have hz1xxMem : MemLp
      (paper3LinearSignalLaplacian p uStar (u (D.a + r))) 2
      (intervalMeasure 1) := by
    apply memLp_two_of_hasDerivAt_Ioo_and_abs_bound_Icc
      (by simpa [Csignal] using
        (paper3UniformSignalStrongConstant_pos p uStar heq.u_pos).le)
    · intro x hx
      exact paper3LinearSignalGradient_hasDerivAt_laplacian
        p uStar (u (D.a + r)) Hlin hx
    · intro x hx
      simpa [Csignal] using (hsignal x hx).2.2.1
  have hfluxRemInt := paper3ChemFluxRemainder_deriv_intervalIntegrable_generalM
    (vStar := vStar) hsol ht Hlin hz1xxMem
  have hreactCont : ContinuousOn
      (fun x => paper3LogisticReaction p
        (intervalDomainLift (u (D.a + r)) x))
      (Set.Icc (0 : ℝ) 1) := by
    have huCont := (hsol.regularity.2.2.2.2.1 (D.a + r) ht).1.1.continuousOn
    have hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        intervalDomainLift (u (D.a + r)) x ≠ 0 := by
      intro x hx
      rw [intervalDomainLift_apply_of_mem _ hx]
      exact (hsol.u_pos_prime (x := (⟨x, hx⟩ : intervalDomainPoint)) ht.1 ht.2).ne'
    unfold paper3LogisticReaction
    exact huCont.mul (continuousOn_const.sub
      (continuousOn_const.mul
        (huCont.rpow_const (fun x hx => Or.inl (hpos x hx)))))
  have hreactInt : IntervalIntegrable
      (fun x => paper3LogisticReaction p
        (intervalDomainLift (u (D.a + r)) x)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hreactCont
  have hlogCont : ContinuousOn
      (paper3IntervalLogisticRemainderProfile p uStar (u (D.a + r)))
      (Set.Icc (0 : ℝ) 1) := by
    unfold paper3IntervalLogisticRemainderProfile paper3LogisticRemainder
    exact hreactCont.add (continuousOn_const.mul hphiCont)
  have hlogMeas : AEStronglyMeasurable
      (paper3IntervalLogisticRemainderProfile p uStar (u (D.a + r)))
      (intervalMeasure 1) :=
    (BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hlogCont).1
  have hremDeriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (paper3ChemFluxRemainderProfileM p uStar vStar
        (u (D.a + r)) (v (D.a + r))) x =
      deriv (intervalFluxM p (u (D.a + r)) (v (D.a + r))) x -
        qlin * paper3LinearSignalLaplacian p uStar (u (D.a + r)) x := by
    intro x hx
    have hactual : HasDerivAt
        (intervalFluxM p (u (D.a + r)) (v (D.a + r)))
        (deriv (intervalFluxM p (u (D.a + r)) (v (D.a + r))) x) x :=
      ((fluxM_contDiffOn_Ioo hsol ht.1 ht.2).differentiableOn
        (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
    have hlinBase := paper3LinearSignalGradient_hasDerivAt_laplacian
      p uStar (u (D.a + r)) Hlin hx
    have hlin : HasDerivAt
        (paper3LinearChemFluxProfile p uStar vStar (u (D.a + r)))
        (qlin * paper3LinearSignalLaplacian p uStar (u (D.a + r)) x) x := by
      exact hlinBase.const_mul qlin
    unfold paper3ChemFluxRemainderProfileM
    exact (hactual.sub hlin).deriv
  have hchemPoint : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |-p.χ₀ * deriv (paper3ChemFluxRemainderProfileM p uStar vStar
        (u (D.a + r)) (v (D.a + r))) x| ≤ Kchem := by
    intro x hx
    rw [abs_mul, abs_neg]
    have hlap : |paper3LinearSignalLaplacian p uStar
        (u (D.a + r)) x| ≤ Csignal := by
      simpa [Csignal] using
        (hsignal x (Set.Ioo_subset_Icc_self hx)).2.2.1
    have hrem : |deriv (paper3ChemFluxRemainderProfileM p uStar vStar
        (u (D.a + r)) (v (D.a + r))) x| ≤
        Cflux + |qlin| * Csignal := by
      rw [hremDeriv x hx]
      calc
        _ ≤ |deriv (intervalFluxM p (u (D.a + r))
            (v (D.a + r))) x| +
            |qlin * paper3LinearSignalLaplacian p uStar
              (u (D.a + r)) x| := abs_sub _ _
        _ ≤ Cflux + |qlin| * Csignal := by
          rw [abs_mul]
          exact add_le_add (hfluxBound x hx)
            (mul_le_mul_of_nonneg_left hlap (abs_nonneg _))
    exact mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
  have hlogPoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |paper3IntervalLogisticRemainderProfile p uStar
        (u (D.a + r)) x| ≤ Klog := by
    intro x hx
    have hquad := paper3UniformLogisticTaylorConstant_bound p heq
      (intervalDomainLift (u (D.a + r)) x) (huNear x hx)
    have hphi := hphiSup x hx
    dsimp [paper3IntervalLogisticRemainderProfile,
      paper3IntervalPerturbationProfile, paper3LogisticRemainder] at hquad hphi ⊢
    calc
      _ ≤ Klog * |intervalDomainLift (u (D.a + r)) x - uStar| ^ 2 := by
        simpa [Klog] using hquad
      _ ≤ Klog * 1 ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sq_le_sq₀ (abs_nonneg _) (by norm_num) |>.2 hphi)
          (by simpa [Klog] using
            (paper3UniformLogisticTaylorConstant_pos p heq).le)
      _ = Klog := by ring
  let chemProfile : ℝ → ℝ := fun x => -p.χ₀ *
    deriv (paper3ChemFluxRemainderProfileM p uStar vStar
      (u (D.a + r)) (v (D.a + r))) x
  let logProfile : ℝ → ℝ :=
    paper3IntervalLogisticRemainderProfile p uStar (u (D.a + r))
  have hKchem : 0 ≤ Kchem := by
    dsimp [Kchem]
    exact mul_nonneg (abs_nonneg _)
      (add_nonneg
        (paper3ChemFluxMDerivPositiveTimeConstant_nonneg
          p (by
            dsimp [ccone, intervalDomainMWeakSupConeFloor]
            linarith [heq.u_pos]) (by
            dsimp [ccone, Mcone, intervalDomainMWeakSupConeFloor,
              intervalDomainMWeakSupConeCeiling]
            linarith [heq.u_pos]) (by
            dsimp [Mcone, intervalDomainMWeakSupConeCeiling]
            linarith [heq.u_pos]) hT.le (by linarith : 0 < T / 2))
        (mul_nonneg (abs_nonneg _)
          (paper3UniformSignalStrongConstant_pos p uStar heq.u_pos).le))
  have hKlog : 0 ≤ Klog := by
    simpa [Klog] using
      (paper3UniformLogisticTaylorConstant_pos p heq).le
  have hchemMeas : AEStronglyMeasurable chemProfile (intervalMeasure 1) :=
    (measurable_const.mul (measurable_deriv _)).aestronglyMeasurable
  have hchemMem : MemLp chemProfile 2 (intervalMeasure 1) := by
    apply memLp_two_of_pointwise_mul_Ioo hKchem hchemMeas (memLp_const 1)
    intro x hx
    simpa [chemProfile] using hchemPoint x hx
  have hchemL2 : intervalL2Size chemProfile ≤ Kchem :=
    intervalL2Size_le_of_pointwise_abs_bound hKchem hchemMem
      (fun x hx => by simpa [chemProfile] using hchemPoint x hx)
  have hlogMem : MemLp logProfile 2 (intervalMeasure 1) := by
    simpa [logProfile] using
      BFormPositiveDatumNegPart.memLp_two_of_continuousOn_Icc hlogCont
  have hlogL2 : intervalL2Size logProfile ≤ Klog :=
    intervalL2Size_le_of_pointwise_abs_bound hKlog hlogMem
      (fun x hx => by
        simpa [logProfile] using hlogPoint x (Set.Ioo_subset_Icc_self hx))
  let Hphys : FullNonlinearRemainderL2Data
      (paper3FullModeNonlinearRemainderCoeffM
        p uStar vStar u v (D.a + r)) :=
    { M := 1
      L := 1
      Kchem := Kchem
      Klog := Klog
      chemProfile := chemProfile
      logProfile := logProfile
      M_nonneg := by norm_num
      L_nonneg := by norm_num
      Kchem_nonneg := hKchem
      Klog_nonneg := hKlog
      chem_memLp := hchemMem
      log_memLp := hlogMem
      chem_l2 := by (have hsimpa := hchemL2; simp only [mul_one, ge_iff_le] at hsimpa ⊢;
                     exact hsimpa)
      log_l2 := by (have hsimpa := hlogL2; simp only [mul_one, ge_iff_le] at hsimpa ⊢; exact hsimpa)
      coeff_eq := by
        intro n
        rw [paper3FullModeNonlinearRemainderCoeffM_eq_parts,
          paper3ChemotaxisRemainderCoeffM_eq_fluxExpansion_cosine_generalM
            hsol ht heq Hsplit Hlin Hquad hfluxRemInt n,
          paper3LogisticRemainderCoeffM_eq_cosine
            p uStar u (D.a + r) n hreactInt hphiInt]
    }
  have hcoeff := Hphys.coeffL2Norm_le
  simpa [Hphys, FullNonlinearRemainderL2Data.quadraticConstant,
    paper3WeakWindowNonlinearL2ConstantGeneralM, Kchem, Klog, Cflux, Csignal,
    qlin, ccone, Mcone, chemProfile, logProfile] using hcoeff
