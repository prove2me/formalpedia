-- Prove2me | solution 1 for Kyprianou.Ch07.noncompoundOriginRecurrenceHasDenseMarginalAccessibilityV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:53:54.065702+00:00
-- url     : https://prove2.me/submissions/0f5f8081-b2fd-4ee4-a3cd-8239618450b4

import Theorems.hex_e0.hex_d9.Thm_Kyprianou_Ch07_rightContinuousVisitsReadOnDenseTimesV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Algebra.Order.Archimedean
import Theorems.hex_e6.hex_cc.Thm_Kyprianou_Ch07_completedLawsGiveDeterministicRestartV2
import Theorems.hex_fd.hex_47.Thm_Kyprianou_Ch07_accessibilitySetClosedV2
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
open MeasureTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch07
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNC : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (h0 : ∀ᵐ w ∂P, ∀ a : ℝ, 0 < a →
      ∀ T : NNReal, ∃ t ≥ T, |X t w| < a) :
    ∀ x ε : ℝ, 0 < ε → ∃ t : NNReal, 0 < P {w | |X t w - x| < ε} := by
  have marginalAccessibilityNegOfOriginReturnsV2
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
      (h0 : ∀ᵐ w ∂P, ∀ a : ℝ, 0 < a → ∀ T : NNReal, ∃ t ≥ T, |X t w| < a)
      {x : ℝ} (hx : ∀ ε : ℝ, 0 < ε → ∃ t : NNReal, 0 < P {w | |X t w - x| < ε}) :
      ∀ ε : ℝ, 0 < ε → ∃ t : NNReal, 0 < P {w | |X t w - -x| < ε} := by
    intro ε hε
    let r := ε/2
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨s,hs⟩ := hx r hr
    let q : ℕ → NNReal := TopologicalSpace.denseSeq NNReal
    have hq : Dense (Set.range q) := TopologicalSpace.denseRange_denseSeq NNReal
    have hRC := hX.2.2.2.2.mono (fun w hw t => (hw t).1)
    have hRet : ∀ᵐ w ∂P, ∃ i : ℕ, s ≤ q i ∧ |X (q i) w| < r := by
      have h := rightContinuousVisitsReadOnDenseTimesV2 P X hRC q hq s r
      filter_upwards [h,h0] with w hw h
      change (∃ t ≥ s, |X t w| < r) = (∃ i : ℕ, s ≤ q i ∧ |X (q i) w| < r) at hw
      exact Eq.mp hw (h r hr s)
    by_contra! hn
    have no (n : ℕ) : ∀ᵐ w ∂P, s ≤ q n → ε ≤ |X (q n) w-X s w- -x| := by
      by_cases hle : s ≤ q n
      · let t := q n - s
        have hst : s + t = q n := add_tsub_cancel_of_le hle
        let B := {y : ℝ | |y - -x| < ε}
        have hB : MeasurableSet B := measurableSet_lt
          (continuous_abs.measurable.comp (measurable_id.sub_const (-x))) measurable_const
        have hh := congrArg (fun M : Measure ℝ => M B) (hX.2.2.1 s t)
        have hinc : Measurable (fun w => X (s+t) w - X s w) := (hX.1 _).sub (hX.1 _)
        rw [Measure.map_apply hinc hB,Measure.map_apply (hX.1 t) hB,hst] at hh
        have hz : P {w | |X (q n) w-X s w- -x| < ε} = 0 := hh.trans (nonpos_iff_eq_zero.mp (hn t))
        filter_upwards [ae_iff.mpr (show P {w | ¬ ε ≤ |X (q n) w-X s w- -x|} = 0 by
          simpa only [not_le] using hz)] with w hw
        exact fun _ => hw
      · exact Eventually.of_forall (fun _ h => False.elim (hle h))
    have hfa : ∀ᵐ w ∂P, ¬ |X s w-x| < r := by
      filter_upwards [ae_all_iff.mpr no,hRet] with w hw hNear hxs
      obtain ⟨i,hi,hy⟩ := hNear
      have hsmall : |X (q i) w-X s w- -x| < ε := by
        calc
          |X (q i) w-X s w- -x| = |X (q i) w + -(X s w-x)| := by ring_nf
          _ ≤ |X (q i) w| + |-(X s w-x)| := abs_add_le _ _
          _ < ε := by rw [abs_neg]; dsimp [r] at hy hxs; linarith
      exact (not_lt_of_ge (hw i hi)) hsmall
    have hz := ae_iff.mp hfa
    simpa only [not_not] using (not_lt_of_ge ((show P {w | |X s w-x| < r} = 0 by
      simpa only [not_not] using hz).le) hs)
  have marginalAccessibilityAdditiveFromRestartV2
      {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
      (X : NNReal → Ω → ℝ)
      (hAdapt : ∀ t, Measurable[F t] (X t))
      (h0 : ∀ᵐ w ∂P, X 0 w = 0)
      (hDet : ∀ (s : NNReal) (B : Set Ω), MeasurableSet[F s] B →
        Measure.map (fun w u => X (s + u) w - X s w) (P.restrict B) =
          P B • Measure.map (fun w u => X u w) P) :
      let S : Set ℝ := {x | ∀ ε : ℝ, 0 < ε → ∃ t : NNReal, 0 < P {w | |X t w - x| < ε}}
      (0 : ℝ) ∈ S ∧ (∀ ⦃x y : ℝ⦄, x ∈ S → y ∈ S → x + y ∈ S) := by
    dsimp only
    constructor
    · intro ε hε
      refine ⟨0,?_⟩
      have he : (Set.univ : Set Ω) =ᵐ[P] {w | |X 0 w - 0| < ε} := by
        filter_upwards [h0] with w hw
        change True = (|X 0 w - 0| < ε)
        simp [hw,hε]
      have hh := measure_congr he
      rw [measure_univ] at hh
      rw [← hh]
      exact zero_lt_one
    · intro x y hx hy ε hε
      obtain ⟨s,hs⟩ := hx (ε/2) (by linarith)
      obtain ⟨t,ht⟩ := hy (ε/2) (by linarith)
      let A : Set Ω := {w | |X s w - x| < ε/2}
      let C : Set (NNReal → ℝ) := {f | |f t - y| < ε/2}
      have hAm : MeasurableSet[F s] A := by
        have he : A = X s ⁻¹' Ioo (x-ε/2) (x+ε/2) := by
          ext w
          change |X s w - x| < ε/2 ↔ x-ε/2 < X s w ∧ X s w < x+ε/2
          rw [abs_lt]
          constructor <;> intro h <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩
        rw [he]
        exact (hAdapt s) measurableSet_Ioo
      have hEval : Measurable (fun f : NNReal → ℝ => f t) := measurable_pi_apply t
      have hC : MeasurableSet C :=
        measurableSet_lt (continuous_abs.measurable.comp (hEval.sub_const y)) measurable_const
      have hXm (t : NNReal) : Measurable (X t) := (hAdapt t).mono (F.le t) le_rfl
      let Y (w : Ω) (u : NNReal) := X (s+u) w - X s w
      let Z (w : Ω) (u : NNReal) := X u w
      have hYm : Measurable Y := measurable_pi_lambda _ fun u => (hXm (s+u)).sub (hXm s)
      have hZm : Measurable Z := measurable_pi_lambda _ hXm
      have hh := congrArg (fun μ : Measure (NNReal → ℝ) => μ C) (hDet s A hAm)
      rw [Measure.map_apply hYm hC, Measure.restrict_apply (hYm hC),
        Measure.smul_apply, Measure.map_apply hZm hC] at hh
      have hprob : 0 < P ((Y ⁻¹' C) ∩ A) := by
        change P ((Y ⁻¹' C) ∩ A) = P A * P {w | |X t w - y| < ε/2} at hh
        rw [hh]
        exact ENNReal.mul_pos hs.ne' ht.ne'
      refine ⟨s+t, hprob.trans_le (measure_mono ?_)⟩
      rintro w ⟨hyw,hxw⟩
      change |X (s+t) w - X s w - y| < ε/2 at hyw
      change |X s w - x| < ε/2 at hxw
      change |X (s+t) w - (x+y)| < ε
      calc
        |X (s+t) w - (x+y)| = |(X (s+t) w - X s w - y) + (X s w - x)| := by ring_nf
        _ ≤ |X (s+t) w - X s w - y| + |X s w - x| := abs_add_le _ _
        _ < ε := by linarith
  classical
  let S := {x : ℝ | ∀ ε : ℝ, 0 < ε → ∃ t : NNReal, 0 < P {w | |X t w-x| < ε}}
  have hc : IsClosed S := accessibilitySetClosedV2 P X
  obtain ⟨Y,F,hA,hYX,hY0,hRC,hDet⟩ := completedLawsGiveDeterministicRestartV2 P X hX
  let E := NullMeasurableSpace Ω P
  let Q : Measure E := P.completion
  letI : IsProbabilityMeasure Q := ⟨by change P univ = 1; exact measure_univ⟩
  let SY := {x : ℝ | ∀ ε : ℝ, 0 < ε → ∃ t : NNReal, 0 < Q {w | |Y t w-x| < ε}}
  have hmass (t : NNReal) (z d : ℝ) : Q {w | |Y t w-z| < d} = P {w | |X t w-z| < d} := by
    change Q {w | |Y t w-z| < d} = Q {w | |X t w-z| < d}
    apply measure_congr
    filter_upwards [hYX] with w hw
    change (|Y t w-z| < d) = (|X t w-z| < d)
    rw [hw t]
  have hSY : SY = S := by
    ext z
    change (∀ d : ℝ, 0 < d → ∃ t : NNReal, 0 < Q {w | |Y t w-z| < d}) ↔ _
    simp only [hmass]
    rfl
  have hadd : (0:ℝ) ∈ S ∧ ∀ ⦃x y : ℝ⦄, x ∈ S → y ∈ S → x+y ∈ S := by
    rw [← hSY]
    exact marginalAccessibilityAdditiveFromRestartV2 Q F Y hA hY0 hDet
  let H : AddSubgroup ℝ := {
    carrier := S
    zero_mem' := hadd.1
    add_mem' := fun ha hb => hadd.2 ha hb
    neg_mem' := fun hx => marginalAccessibilityNegOfOriginReturnsV2 P X hX h0 hx }
  have hd : Dense (H : Set ℝ) := by
    rcases H.dense_or_cyclic with h | ⟨a,ha⟩
    · exact h
    · exfalso
      have hsupport (t : NNReal) : ∀ᵐ w ∂P, X t w ∈ S := by
        let M := P.map (X t)
        have hsp : ∀ᵐ w ∂P, X t w ∈ M.support :=
          ae_of_ae_map (hX.1 t).aemeasurable (Measure.support_mem_ae (μ := M))
        filter_upwards [hsp] with w hw ε he
        refine ⟨t,?_⟩
        have hb := (Measure.mem_support_iff_forall _).mp hw (Metric.ball (X t w) ε)
          (Metric.ball_mem_nhds _ he)
        rw [show M = P.map (X t) from rfl, Measure.map_apply (hX.1 t) Metric.isOpen_ball.measurableSet] at hb
        simpa only [Set.preimage,Metric.mem_ball,Real.dist_eq] using hb
      let V := (volume : Measure ℝ).restrict (Ioi 0)
      have hal (n : ℤ) : ∀ᵐ t ∂V, P {w | X t.toNNReal w = n • a} = 0 :=
        Kyprianou.Ch06.Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2 P X hX hNC _
      have hV : V ≠ 0 := by
        intro hz
        have he := congrArg (fun M : Measure ℝ => M univ) hz
        simp [V, Real.volume_Ioi] at he
      haveI : NeZero V := ⟨hV⟩
      obtain ⟨t,ht⟩ := (ae_all_iff.mpr hal).exists
      have hne (n : ℤ) : ∀ᵐ w ∂P, X t.toNNReal w ≠ n • a := by
        apply ae_iff.mpr
        simpa only [not_not] using ht n
      obtain ⟨w,hgood⟩ := ((hsupport t.toNNReal).and (ae_all_iff.mpr hne)).exists
      have hcl : X t.toNNReal w ∈ H := hgood.1
      rw [ha, AddSubgroup.mem_closure_singleton] at hcl
      obtain ⟨n,hn⟩ := hcl
      exact hgood.2 n hn.symm
  have he : S = univ := hc.closure_eq ▸ hd.closure_eq
  intro x
  show x ∈ S
  rw [he]
  exact mem_univ x
