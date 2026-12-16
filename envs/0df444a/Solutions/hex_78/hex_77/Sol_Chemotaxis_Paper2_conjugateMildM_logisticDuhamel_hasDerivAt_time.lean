-- Prove2me | solution 1 for Chemotaxis.Paper2.conjugateMildM_logisticDuhamel_hasDerivAt_time
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:12:36.668246+00:00
-- url     : https://prove2.me/submissions/994c3c2c-919a-4d82-a6a0-eab22086bdbb

import Definitions.hex_a8.hex_b8.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildInteriorC2
import Definitions.hex_73.hex_97.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildLogisticTimeDerivative
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Theorems.hex_4a.hex_79.Thm_Chemotaxis_Paper2_conjugateMildM_timeSlice_continuousOn_Ioc
import Theorems.hex_6d.hex_81.Thm_Chemotaxis_Paper2_intervalFullDuhamel_hasDerivAt_time_of_uniform_trace_late_holder

set_option maxSynthPendingDepth 3

section
open Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise continuity in the first variable and a uniform positive-power
Holder modulus in the second variable imply joint continuity on a product set. -/
theorem jointContinuousOn_of_timeSlices_and_uniformHolder
    {f : ℝ → ℝ → ℝ} {I X : Set ℝ} {K theta : ℝ}
    (hK : 0 ≤ K) (htheta : 0 < theta)
    (htime : ∀ x ∈ X, ContinuousOn (fun t ↦ f t x) I)
    (hholder : ∀ t ∈ I, ∀ x ∈ X, ∀ y ∈ X,
      |f t x - f t y| ≤ K * |x - y| ^ theta) :
    ContinuousOn (Function.uncurry f) (I ×ˢ X) := by
  rw [Metric.continuousOn_iff]
  intro q hq eps heps
  obtain ⟨hqI, hqX⟩ := Set.mem_prod.mp hq
  have heps2 : 0 < eps / 2 := by linarith
  have htime_q := htime q.2 hqX
  rw [Metric.continuousOn_iff] at htime_q
  obtain ⟨delta_t, hdelta_t, htime_delta⟩ :=
    htime_q q.1 hqI (eps / 2) heps2
  let modulus : ℝ × ℝ → ℝ :=
    fun z ↦ K * |z.2 - q.2| ^ theta
  have hmodulus_cont : Continuous modulus := by
    dsimp [modulus]
    have habs_cont : Continuous (fun z : ℝ × ℝ ↦ |z.2 - q.2|) := by
      fun_prop
    exact continuous_const.mul
      (habs_cont.rpow_const (fun _ ↦ Or.inr htheta.le))
  have hmodulus_q : modulus q = 0 := by
    simp [modulus, htheta.ne']
  have hmodulus_cont_at : ContinuousAt modulus q :=
    hmodulus_cont.continuousAt
  rw [Metric.continuousAt_iff] at hmodulus_cont_at
  obtain ⟨delta_x, hdelta_x, hmodulus_delta⟩ :=
    hmodulus_cont_at (eps / 2) heps2
  refine ⟨min delta_t delta_x, lt_min hdelta_t hdelta_x, ?_⟩
  intro z hz hzdist
  obtain ⟨hzI, hzX⟩ := Set.mem_prod.mp hz
  have hzdist_t : dist z.1 q.1 < delta_t := by
    calc
      dist z.1 q.1 ≤ dist z q := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      _ < delta_t := lt_of_lt_of_le hzdist (min_le_left _ _)
  have hzdist_x : dist z q < delta_x :=
    lt_of_lt_of_le hzdist (min_le_right _ _)
  have htime_close := htime_delta z.1 hzI hzdist_t
  have hmodulus_close := hmodulus_delta hzdist_x
  have hmodulus_nonneg : 0 ≤ modulus z :=
    mul_nonneg hK (Real.rpow_nonneg (abs_nonneg _) _)
  have hspace_close : K * |z.2 - q.2| ^ theta < eps / 2 := by
    rw [hmodulus_q, Real.dist_eq, sub_zero,
      abs_of_nonneg hmodulus_nonneg] at hmodulus_close
    exact hmodulus_close
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq]
  calc
    |f z.1 z.2 - f q.1 q.2|
        ≤ |f z.1 z.2 - f z.1 q.2| +
            |f z.1 q.2 - f q.1 q.2| :=
          abs_sub_le _ _ _
    _ < eps / 2 + eps / 2 := by
      apply add_lt_add_of_le_of_lt
      · exact (hholder z.1 hzI z.2 hzX q.2 hqX).trans
          hspace_close.le
      · simpa [Real.dist_eq] using htime_close
    _ = eps := by ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A Holder modulus uniform on every positive-time strip is enough for joint
continuity on the open positive-time slab.  The modulus may deteriorate as the
lower time cutoff tends to zero. -/
theorem jointContinuousOn_Ioo_of_timeSlices_and_positiveStripHolder
    {f : ℝ → ℝ → ℝ} {T : ℝ} {X : Set ℝ} {theta : ℝ}
    (htheta : 0 < theta)
    (htime : ∀ x ∈ X,
      ContinuousOn (fun t ↦ f t x) (Set.Ioo (0 : ℝ) T))
    (hholder : ∀ tau : ℝ, 0 < tau →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc tau T, ∀ x ∈ X, ∀ y ∈ X,
        |f t x - f t y| ≤ K * |x - y| ^ theta) :
    ContinuousOn (Function.uncurry f)
      (Set.Ioo (0 : ℝ) T ×ˢ X) := by
  intro q hq
  obtain ⟨hq_time, hqX⟩ := Set.mem_prod.mp hq
  let tau : ℝ := q.1 / 2
  have htau_pos : 0 < tau := by
    dsimp [tau]
    linarith [hq_time.1]
  have htau_q : tau < q.1 := by
    dsimp [tau]
    linarith [hq_time.1]
  obtain ⟨K, hK, hKholder⟩ := hholder tau htau_pos
  have htime_local : ∀ x ∈ X,
      ContinuousOn (fun t ↦ f t x) (Set.Ioo tau T) := by
    intro x hx
    exact (htime x hx).mono (by
      intro t ht
      exact ⟨htau_pos.trans ht.1, ht.2⟩)
  have hholder_local : ∀ t ∈ Set.Ioo tau T, ∀ x ∈ X, ∀ y ∈ X,
      |f t x - f t y| ≤ K * |x - y| ^ theta := by
    intro t ht x hx y hy
    exact hKholder t ⟨ht.1.le, ht.2.le⟩ x hx y hy
  have hjoint_local :=
    jointContinuousOn_of_timeSlices_and_uniformHolder
      hK htheta htime_local hholder_local
  have hq_local : q ∈ Set.Ioo tau T ×ˢ X :=
    Set.mem_prod.mpr ⟨⟨htau_q, hq_time.2⟩, hqX⟩
  apply (hjoint_local q hq_local).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Set.Ioi tau ×ˢ Set.univ,
    prod_mem_nhds (Ioi_mem_nhds htau_q) Filter.univ_mem, ?_⟩
  intro z hz
  obtain ⟨hz_open, hz_global⟩ := hz
  obtain ⟨hz_tau, _hz_univ⟩ := Set.mem_prod.mp hz_open
  obtain ⟨hz_time, hzX⟩ := Set.mem_prod.mp hz_global
  exact Set.mem_prod.mpr ⟨⟨hz_tau, hz_time.2⟩, hzX⟩
end Chemotaxis.Paper2
end
end

section
open Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Joint continuity on `(0,T) × [0,1]` gives a uniform-in-space time trace at
every strict positive target time. -/
theorem jointContinuousOn_Ioo_prod_Icc_tendstoUniformlyOn
    {F : ℝ → ℝ → ℝ} {T t : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    TendstoUniformlyOn F (F t) (𝓝 t) (Set.Icc (0 : ℝ) 1) := by
  let a : ℝ := t / 2
  let b : ℝ := (t + T) / 2
  have ha : 0 < a := by
    dsimp [a]
    linarith [ht.1]
  have hat : a < t := by
    dsimp [a]
    linarith [ht.1]
  have htb : t < b := by
    dsimp [b]
    linarith [ht.2]
  have hbT : b < T := by
    dsimp [b]
    linarith [ht.2]
  have hsub :
      Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1 ⊆
        Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro q hq
    obtain ⟨hs, hx⟩ := Set.mem_prod.mp hq
    exact Set.mem_prod.mpr
      ⟨⟨ha.trans_le hs.1, hs.2.trans_lt hbT⟩, hx⟩
  have hcompact : IsCompact
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    hcompact.uniformContinuousOn_of_continuous (hF.mono hsub)
  have htrace : TendstoUniformlyOn F (F t)
      (𝓝[Set.Icc a b] t) (Set.Icc (0 : ℝ) 1) :=
    huc.tendstoUniformlyOn ⟨hat.le, htb.le⟩
  have hwindow : Set.Icc a b ∈ 𝓝 t := Icc_mem_nhds hat htb
  have hnhds : 𝓝[Set.Icc a b] t = 𝓝 t :=
    nhdsWithin_eq_nhds.mpr hwindow
  simpa [hnhds] using htrace
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The lifted faithful mild solution is jointly continuous on the whole
strict-positive-time physical slab, including both spatial endpoints. -/
theorem conjugateMildM_jointValue_u
    {p : CM2Params} {u0 : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u0)
    (hu0_bound : ∀ y, |intervalDomainLift u0 y| ≤ D.M)
    (hu0_meas : AEStronglyMeasurable
      (intervalDomainLift u0) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry
        (fun (t : ℝ) (x : ℝ) ↦ intervalDomainLift (D.u t) x))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  apply jointContinuousOn_Ioo_of_timeSlices_and_positiveStripHolder
    (theta := (1 : ℝ) / 2) (by norm_num)
  · intro x hx
    have htime := conjugateMildM_timeSlice_continuousOn_Ioc
      D hu0_bound hu0_meas ⟨x, hx⟩
    have htime_open := htime.mono (by
      intro t (ht : t ∈ Set.Ioo (0 : ℝ) D.T)
      exact ⟨ht.1, ht.2.le⟩)
    simpa [intervalDomainLift, hx] using htime_open
  · intro tau htau
    obtain ⟨K, hK, hholder⟩ := conjugateMildM_positiveTime_holder
      D hu0_bound hu0_meas
        (θ := (1 : ℝ) / 2) (τ := tau)
        (by norm_num) (by norm_num) htau
    refine ⟨K, hK, ?_⟩
    intro t ht x hx y hy
    simpa [intervalDomainLift, hx, hy] using
      hholder t ht ⟨x, hx⟩ ⟨y, hy⟩
end Chemotaxis.Paper2
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure intervalDomainConstExtend
  constExtend_continuous constExtend_eq_lift_on_Icc semigroupOperator_constExtend_eq_lift)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem constExtend_eq_apply_unitClip_from_766c08f4b5
    (f : intervalDomainPoint → ℝ) (y : ℝ) :
    intervalDomainConstExtend f y = f (unitClip y) := by
  unfold intervalDomainConstExtend unitClip
  by_cases h0 : y ≤ 0
  · simp only [dif_pos h0]
    congr 1
    apply Subtype.ext
    simp [min_eq_left (h0.trans zero_le_one), max_eq_left h0]
  · simp only [dif_neg h0]
    by_cases h1 : 1 ≤ y
    · simp only [dif_pos h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_right h1]
    · simp only [dif_neg h1]
      congr 1
      apply Subtype.ext
      simp [min_eq_left (le_of_not_ge h1), max_eq_right (le_of_not_ge h0)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The actual lifted logistic source is jointly continuous on the faithful
strict-positive-time closed spatial slab. -/
theorem conjugateMildM_logisticLifted_jointContinuousOn
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1)) :
    ContinuousOn
      (Function.uncurry (fun t : ℝ => logisticLifted p (D.u t)))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hu := conjugateMildM_jointValue_u D hu₀_bound hu₀_meas
  have hpoly : ContinuousOn
      (fun q : ℝ × ℝ =>
        intervalDomainLift (D.u q.1) q.2 *
          (p.a - p.b * intervalDomainLift (D.u q.1) q.2 ^ p.α))
      (Set.Ioo (0 : ℝ) D.T ×ˢ Set.Icc (0 : ℝ) 1) :=
    hu.mul (continuousOn_const.sub
      (continuousOn_const.mul
        (hu.rpow_const (fun _ _ => Or.inr p.hα.le))))
  refine hpoly.congr ?_
  intro q hq
  have hx := (Set.mem_prod.mp hq).2
  simp [Function.uncurry, logisticLifted, intervalLogisticSource,
    intervalDomainLift, hx]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The cutoff constant-extension source is jointly measurable on all of
space-time. -/
theorem conjugateMildMLogisticConstCutoff_measurable
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    Measurable (Function.uncurry (conjugateMildMLogisticConstCutoff D)) := by
  have hsource : Measurable
      (fun q : ℝ × ℝ => logisticLifted p (D.u q.1) q.2) :=
    logisticLifted_joint_measurable_of_hasJoint D.hmeas
  have hclipMap : Continuous
      (fun q : ℝ × ℝ => (q.1, (unitClip q.2).1)) :=
    continuous_fst.prodMk
      (continuous_subtype_val.comp (unitClip_continuous.comp continuous_snd))
  have hcomp : Measurable
      (fun q : ℝ × ℝ => logisticLifted p (D.u q.1) (unitClip q.2).1) :=
    hsource.comp hclipMap.measurable
  have htime : MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ q.1 ≤ D.T} :=
    (isOpen_Ioi.preimage continuous_fst).measurableSet.inter
      (isClosed_Iic.preimage continuous_fst).measurableSet
  have hite : Measurable
      (fun q : ℝ × ℝ =>
        if 0 < q.1 ∧ q.1 ≤ D.T then
          logisticLifted p (D.u q.1) (unitClip q.2).1 else 0) :=
    Measurable.ite htime hcomp measurable_const
  convert hite using 1
  funext q
  by_cases hwin : 0 < q.1 ∧ q.1 ≤ D.T
  · change
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u q.1)) q.2
       else 0) =
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        logisticLifted p (D.u q.1) (unitClip q.2).1 else 0)
    rw [if_pos hwin, if_pos hwin, _root_.Chemotaxis.Paper2.constExtend_eq_apply_unitClip_from_766c08f4b5]
    simp [logisticLifted, intervalDomainLift]
  · change
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u q.1)) q.2
       else 0) =
      (if 0 < q.1 ∧ q.1 ≤ D.T then
        logisticLifted p (D.u q.1) (unitClip q.2).1 else 0)
    simp [hwin]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every spatial slice of the cutoff representative is globally continuous. -/
theorem conjugateMildMLogisticConstCutoff_continuous
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Continuous (conjugateMildMLogisticConstCutoff D s) := by
  intro s
  by_cases hwin : 0 < s ∧ s ≤ D.T
  · change Continuous (fun y =>
      if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0)
    simp only [hwin]
    apply constExtend_continuous
    have hu : Continuous (D.u s) := D.hcont s hwin.1 hwin.2
    unfold intervalLogisticSource
    exact hu.mul (continuous_const.sub
      (continuous_const.mul (hu.rpow_const (fun _ => Or.inr p.hα.le))))
  · change Continuous (fun y =>
      if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0)
    simpa only [hwin, if_false] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Global uniform bound for the cutoff representative. -/
theorem conjugateMildMLogisticConstCutoff_bound
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s y, |conjugateMildMLogisticConstCutoff D s y| ≤
      D.M * (p.a + p.b * D.M ^ p.α) := by
  intro s y
  by_cases hwin : 0 < s ∧ s ≤ D.T
  · change
      |if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0| ≤ _
    rw [if_pos hwin, _root_.Chemotaxis.Paper2.constExtend_eq_apply_unitClip_from_766c08f4b5]
    have hbound := Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lift_abs_bound
      p D.hM (fun z => D.hbound s hwin.1 hwin.2 z) (unitClip y).1
    simpa [logisticLifted, intervalDomainLift, (unitClip y).2] using hbound
  · change
      |if 0 < s ∧ s ≤ D.T then
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) y else 0| ≤ _
    rw [if_neg hwin, abs_zero]
    exact logisticCutoffSource_boundConst_nonneg (p := p) D.hM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Integrability of every cutoff representative slice against the physical
interval measure. -/
theorem conjugateMildMLogisticConstCutoff_integrable
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ s, Integrable (conjugateMildMLogisticConstCutoff D s)
      (intervalMeasure 1) := by
  intro s
  exact (conjugateMildMLogisticConstCutoff_continuous D s).continuousOn.integrableOn_Icc
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- At an interior target time, the cutoff representative converges uniformly
in the physical spatial variable to its target slice. -/
theorem conjugateMildMLogisticConstCutoff_uniformTrace
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t : ℝ} (ht : 0 < t) (htT : t < D.T) :
    TendstoUniformlyOn (conjugateMildMLogisticConstCutoff D)
      (conjugateMildMLogisticConstCutoff D t) (𝓝 t)
      (Set.Icc (0 : ℝ) 1) := by
  have hactual := jointContinuousOn_Ioo_prod_Icc_tendstoUniformlyOn
    (conjugateMildM_logisticLifted_jointContinuousOn D hu₀_bound hu₀_meas)
    ⟨ht, htT⟩
  have hevent : ∀ᶠ s in 𝓝 t,
      Set.EqOn (fun x => logisticLifted p (D.u s) x)
        (conjugateMildMLogisticConstCutoff D s) (Set.Icc (0 : ℝ) 1) := by
    filter_upwards [Ioo_mem_nhds ht htT] with s hs x hx
    rw [conjugateMildMLogisticConstCutoff, if_pos ⟨hs.1, hs.2.le⟩,
      constExtend_eq_lift_on_Icc hx]
    rfl
  have hleft := hactual.congr hevent
  apply hleft.congr_right
  intro x hx
  rw [conjugateMildMLogisticConstCutoff, if_pos ⟨ht, htT.le⟩,
    constExtend_eq_lift_on_Icc hx]
  rfl
end Chemotaxis.Paper2
end
end

open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
open Chemotaxis
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure intervalDomainConstExtend
  constExtend_continuous constExtend_eq_lift_on_Icc semigroupOperator_constExtend_eq_lift)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t < D.T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ => ∫ s in (0 : ℝ)..tau,
        intervalFullSemigroupOperator (tau - s)
          (logisticLifted p (D.u s)) x)
      ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) y) x) +
        logisticLifted p (D.u t) x) t := by
  let H : ℝ → ℝ → ℝ := conjugateMildMLogisticConstCutoff D
  let CQ : ℝ := D.M * (p.a + p.b * D.M ^ p.α)
  have hCQ : 0 ≤ CQ := by
    dsimp [CQ]
    exact logisticCutoffSource_boundConst_nonneg (p := p) D.hM
  obtain ⟨HQ, hHQ, hholder⟩ :=
    conjugateMildM_logisticLifted_positiveTime_holder_uniform
      D hu₀_bound hu₀_meas (show 0 < t / 2 by linarith)
  have hmain := intervalFullDuhamel_hasDerivAt_time_of_uniform_trace_late_holder
    ht (show 0 < (1 : ℝ) / 4 by norm_num)
      (show (1 : ℝ) / 4 < 1 by norm_num) hCQ hHQ
      (show Measurable (Function.uncurry H) by
        simpa [H] using conjugateMildMLogisticConstCutoff_measurable D)
      (show ∀ s, Continuous (H s) by
        simpa [H] using conjugateMildMLogisticConstCutoff_continuous D)
      (show ∀ s, Integrable (H s) (intervalMeasure 1) by
        simpa [H] using conjugateMildMLogisticConstCutoff_integrable D)
      (show ∀ s y, |H s y| ≤ CQ by
        simpa [H, CQ] using conjugateMildMLogisticConstCutoff_bound D)
      (show TendstoUniformlyOn H (H t) (𝓝 t) (Set.Icc (0 : ℝ) 1) by
        simpa [H] using conjugateMildMLogisticConstCutoff_uniformTrace
          D hu₀_bound hu₀_meas ht htT)
      (fun s hts hst a ha b hb => by
        have hsT : s ≤ D.T := (hst.trans htT).le
        have hae : H s a = logisticLifted p (D.u s) a := by
          dsimp [H, conjugateMildMLogisticConstCutoff]
          rw [if_pos ⟨by linarith [hts, ht], hsT⟩,
            constExtend_eq_lift_on_Icc (Set.Ioo_subset_Icc_self ha)]
          rfl
        have hbe : H s b = logisticLifted p (D.u s) b := by
          dsimp [H, conjugateMildMLogisticConstCutoff]
          rw [if_pos ⟨by linarith [hts, ht], hsT⟩,
            constExtend_eq_lift_on_Icc (Set.Ioo_subset_Icc_self hb)]
          rfl
        rw [hae, hbe]
        exact hholder s hts.le hsT a ha b hb)
      hx
  have hvalue_eq : ∀ tau, 0 < tau → tau ≤ D.T →
      (∫ s in (0 : ℝ)..tau,
        intervalFullSemigroupOperator (tau - s) (H s) x) =
      ∫ s in (0 : ℝ)..tau,
        intervalFullSemigroupOperator (tau - s)
          (logisticLifted p (D.u s)) x := by
    intro tau htau htauT
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le htau.le]
    filter_upwards with s hs
    have hHs : H s =
        intervalDomainConstExtend (intervalLogisticSource p (D.u s)) := by
      funext y
      dsimp [H, conjugateMildMLogisticConstCutoff]
      rw [if_pos ⟨hs.1, hs.2.trans htauT⟩]
    rw [hHs]
    exact semigroupOperator_constExtend_eq_lift
  have hevent :
      (fun tau : ℝ => ∫ s in (0 : ℝ)..tau,
        intervalFullSemigroupOperator (tau - s) (H s) x) =ᶠ[𝓝 t]
      (fun tau : ℝ => ∫ s in (0 : ℝ)..tau,
        intervalFullSemigroupOperator (tau - s)
          (logisticLifted p (D.u s)) x) := by
    filter_upwards [Ioo_mem_nhds ht htT] with tau htau
    exact hvalue_eq tau htau.1 htau.2.le
  have hderiv_eq :
      (∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (H s) z) y) x) =
      ∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) y) x := by
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le ht.le]
    filter_upwards with s hs
    have hspace :
        (fun z : ℝ => intervalFullSemigroupOperator (t - s) (H s) z) =
        fun z : ℝ => intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z := by
      funext z
      have hHs : H s =
          intervalDomainConstExtend (intervalLogisticSource p (D.u s)) := by
        funext y
        dsimp [H, conjugateMildMLogisticConstCutoff]
        rw [if_pos ⟨hs.1, hs.2.trans htT.le⟩]
      rw [hHs]
      exact semigroupOperator_constExtend_eq_lift
    rw [hspace]
  have htrace_eq : H t x = logisticLifted p (D.u t) x := by
    dsimp [H, conjugateMildMLogisticConstCutoff]
    rw [if_pos ⟨ht, htT.le⟩,
      constExtend_eq_lift_on_Icc hx]
    rfl
  rw [hderiv_eq, htrace_eq] at hmain
  exact hmain.congr_of_eventuallyEq hevent.symm
