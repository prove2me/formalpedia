-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.irregularNegativeOccupationProportionality
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T12:16:28.625285+00:00
-- url     : https://prove2.me/submissions/7e37d078-86a7-4bfb-805a-48a14a7a1170

import Theorems.hex_ec.hex_e4.Thm_Kyprianou_Ch06_WorkerC_adaptedContinuousOccupationClock
import Theorems.hex_d4.hex_92.Thm_Kyprianou_Ch06_WorkerC_occupationClockSupport
import Theorems.hex_cd.hex_c9.Thm_Kyprianou_Ch06_WorkerC_occupationClockRawRegeneration
import Theorems.hex_61.hex_27.Thm_Kyprianou_Ch06_boundedPredictableRewardSumVariance
import Theorems.hex_a7.hex_8b.Thm_Kyprianou_Ch06_WorkerC_localTimeRegenerationFromContactApproximation
import Theorems.hex_84.hex_56.Thm_Kyprianou_Ch06_WorkerC3_commonClockInverseStoppedContactVersionWithoutCompleteness
import Theorems.hex_b8.hex_89.Thm_Kyprianou_Ch06_WorkerC3_commonClockInversePositiveOccupationTail
import Theorems.hex_67.hex_6f.Thm_Kyprianou_Ch06_WorkerC_inverseMeshShiftedTripleRegeneration
import Theorems.hex_a2.hex_d4.Thm_Kyprianou_Ch06_WorkerC_continuousClockInverseInterval
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_a0.hex_98.Thm_Kyprianou_Ch06_commonCountLimitProportionality
import Theorems.hex_1e.hex_a4.Thm_Kyprianou_Ch06_WorkerC3_maximumOccupationRawPathFunctional
import Theorems.hex_c8.hex_77.Thm_Kyprianou_Ch06_WorkerC3_occupationIncrementAtContact
import Theorems.hex_e7.hex_e5.Thm_Kyprianou_Ch06_WorkerC_maximumContactJointVersion
import Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.L2Space
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

private theorem exists_dyadic_between {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ n m : ℕ, a < (m : ℝ) / (2 : ℝ)^n ∧ (m : ℝ) / (2 : ℝ)^n < b := by
  have hpow : Tendsto (fun n : Nat => (1 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
    simp only [one_div, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ :=
    (hpow.eventually (Iio_mem_nhds (sub_pos.mpr hab))).exists
  have hn' : (1 : ℝ) / 2 ^ n < b - a := by simpa using hn
  let m : Nat := Nat.floor (a * (2 : ℝ)^n) + 1
  have hden : 0 < (2 : ℝ)^n := pow_pos (by norm_num) _
  have hmlower : a * (2 : ℝ)^n < (m : ℝ) := by
    simpa [m] using Nat.lt_floor_add_one (a * (2 : ℝ)^n)
  have hmupper : (m : ℝ) ≤ a * (2 : ℝ)^n + 1 := by
    have hfloor : (Nat.floor (a * (2 : ℝ)^n) : ℝ) ≤ a * (2 : ℝ)^n :=
      Nat.floor_le (mul_nonneg ha (by positivity))
    simpa [m] using add_le_add_right hfloor 1
  refine ⟨n, m, ?_, ?_⟩
  · apply (lt_div_iff₀ hden).2
    simpa [mul_comm] using hmlower
  · have hdiv : (m : ℝ) / (2 : ℝ)^n ≤ a + 1 / (2 : ℝ)^n := by
      apply (div_le_iff₀ hden).2
      have hmul : (a + 1 / (2 : ℝ)^n) * (2 : ℝ)^n =
          a * (2 : ℝ)^n + 1 := by
        field_simp [ne_of_gt hden]
      rw [hmul]
      exact hmupper
    linarith

private theorem tendstoInMeasure_of_integral_sq_tendsto_zero
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (f : Nat → Omega → Real)
    (hf : ∀ n, Measurable (f n))
    (hInt : ∀ n, Integrable (fun w => (f n w)^2) P)
    (h0 : Tendsto (fun n => ∫ w, (f n w)^2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop (fun _ => 0) := by
  rw [MeasureTheory.tendstoInMeasure_iff_norm]
  intro ε hε
  let q : ENNReal := ENNReal.ofReal (ε^2)
  let Q : Nat → Omega → ENNReal := fun n w => ENNReal.ofReal ((f n w)^2)
  have hqpos : 0 < q := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
  have hqtop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hQmeas (n : Nat) : Measurable (Q n) := by
    dsimp [Q]
    fun_prop
  have hQint (n : Nat) :
      ∫⁻ w, Q n w ∂P = ENNReal.ofReal (∫ w, (f n w)^2 ∂P) := by
    dsimp [Q]
    exact (ofReal_integral_eq_lintegral_ofReal (hInt n)
      (Eventually.of_forall (fun w => sq_nonneg (f n w)))).symm
  have hreal : Tendsto
      (fun n => (∫ w, (f n w)^2 ∂P) / ε^2) atTop (𝓝 0) := by
    simpa using h0.div_const (ε^2)
  have hupper : Tendsto
      (fun n => ENNReal.ofReal ((∫ w, (f n w)^2 ∂P) / ε^2))
      atTop (𝓝 0) := by
    change Tendsto
      (ENNReal.ofReal ∘ fun n => (∫ w, (f n w)^2 ∂P) / ε^2)
      atTop (𝓝 0)
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal)
  have hbound (n : Nat) : P {w | ε ≤ ‖f n w‖} ≤
      ENNReal.ofReal ((∫ w, (f n w)^2 ∂P) / ε^2) := by
    have hsubset : {w | ε ≤ ‖f n w‖} ⊆ {w | q ≤ Q n w} := by
      intro w hw
      change ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal ((f n w)^2)
      apply ENNReal.ofReal_le_ofReal
      have hsq : ε^2 ≤ ‖f n w‖^2 :=
        (sq_le_sq₀ hε.le (norm_nonneg _)).2 hw
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    have hmark : P {w | ε ≤ ‖f n w‖} ≤ (∫⁻ w, Q n w ∂P) / q := by
      calc
        P {w | ε ≤ ‖f n w‖} ≤ P {w | q ≤ Q n w} := measure_mono hsubset
        _ ≤ (∫⁻ w, Q n w ∂P) / q :=
          meas_ge_le_lintegral_div (hQmeas n).aemeasurable hqpos.ne' hqtop
    rw [hQint n] at hmark
    have hdiv : ENNReal.ofReal (∫ w, (f n w)^2 ∂P) / q =
        ENNReal.ofReal ((∫ w, (f n w)^2 ∂P) / ε^2) := by
      dsimp [q]
      rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε)]
    rw [hdiv] at hmark
    exact hmark
  have hprob : Tendsto (fun n => P {w | ε ≤ ‖f n w‖}) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      exact Eventually.of_forall (fun n => lt_of_lt_of_le ha bot_le)
    · intro a ha
      filter_upwards [hupper.eventually (Iio_mem_nhds ha)] with n hn
      exact lt_of_le_of_lt (hbound n) hn
  simpa only [Pi.zero_apply, sub_zero] using hprob

namespace Kyprianou.Ch06.InverseMesh74de

/-- A bounded row of chosen versions has pointwise ordered replacements. -/
noncomputable def suffixStop {Ω : Type} (T : ℕ → Ω → WithTop ℝ≥0) (K i : ℕ)
    (w : Ω) : WithTop ℝ≥0 :=
  (Finset.Icc i K).inf (fun j => T j w)

theorem suffixStop_le {Ω : Type} (T : ℕ → Ω → WithTop ℝ≥0) (K i : ℕ)
    (hi : i ≤ K) (w : Ω) : suffixStop T K i w ≤ T i w :=
  Finset.inf_le (Finset.mem_Icc.mpr ⟨le_rfl, hi⟩)

theorem suffixStop_mono {Ω : Type} (T : ℕ → Ω → WithTop ℝ≥0) (K : ℕ) (w : Ω) :
    Monotone (fun i => suffixStop T K i w) := by
  intro i j hij
  apply Finset.le_inf
  intro k hk
  obtain ⟨hjk, hkK⟩ := Finset.mem_Icc.mp hk
  exact Finset.inf_le (Finset.mem_Icc.mpr ⟨hij.trans hjk, hkK⟩)

theorem suffixStop_isStop {Ω : Type} (F : ℝ≥0 → MeasurableSpace Ω)
    (T : ℕ → Ω → WithTop ℝ≥0) (hT : ∀ i, IsStopTime F (T i)) (K i : ℕ) :
    IsStopTime F (suffixStop T K i) := by
  intro t
  have he : {w | suffixStop T K i w ≤ (t : WithTop ℝ≥0)} =
      ⋃ j ∈ Finset.Icc i K, {w | T j w ≤ (t : WithTop ℝ≥0)} := by
    ext w
    simp only [suffixStop, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop,
      Finset.inf_le_iff (WithTop.coe_lt_top t)]
  rw [he]
  exact (Finset.Icc i K).measurableSet_biUnion fun j _ => hT j t

theorem suffixStop_ae {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℕ → Ω → WithTop ℝ≥0) (hord : ∀ᵐ w ∂P, Monotone (fun i => T i w))
    (K i : ℕ) (hi : i ≤ K) : suffixStop T K i =ᵐ[P] T i := by
  filter_upwards [hord] with w hw
  apply le_antisymm (suffixStop_le T K i hi w)
  exact Finset.le_inf fun j hj => hw (Finset.mem_Icc.mp hj).1

theorem stoppedInfo_mono {Ω : Type} (F : ℝ≥0 → MeasurableSpace Ω)
    (S T : Ω → WithTop ℝ≥0) (hS : IsStopTime F S) (hT : IsStopTime F T)
    (hle : ∀ w, S w ≤ T w) : InformationAtStop F S ≤ InformationAtStop F T := by
  intro H hH
  apply (WorkerC.stoppedInformationCharacterisation F T hT H).2
  intro t
  have hcut := (WorkerC.stoppedInformationCharacterisation F S hS H).1 hH t
  have he : H ∩ {w | T w ≤ (t : WithTop ℝ≥0)} =
      (H ∩ {w | S w ≤ (t : WithTop ℝ≥0)}) ∩ {w | T w ≤ (t : WithTop ℝ≥0)} := by
    ext w
    exact ⟨fun hw => ⟨⟨hw.1, (hle w).trans hw.2⟩, hw.2⟩, fun hw => ⟨hw.1.1, hw.2⟩⟩
  rw [he]
  exact hcut.inter (hT t)

noncomputable def rowFiltration {Ω : Type} [m : MeasurableSpace Ω]
    (F : ℝ≥0 → MeasurableSpace Ω) (T : ℕ → Ω → WithTop ℝ≥0)
    (hT : ∀ i, IsStopTime F (T i)) (K : ℕ) : Filtration ℕ m where
  seq i := InformationAtStop F (suffixStop T K i) ⊓ m
  mono' := by
    intro i j hij
    exact inf_le_inf_right m (stoppedInfo_mono F _ _ (suffixStop_isStop F T hT K i)
      (suffixStop_isStop F T hT K j) fun w => suffixStop_mono T K w hij)
  le' := fun _ => inf_le_right

/-- The stopped versions may be infinite, at which time the mission's
stopped information can include sets outside the ambient sigma algebra. -/
theorem alive_measurable {Ω : Type} [m : MeasurableSpace Ω]
    (F : ℝ≥0 → MeasurableSpace Ω) (hF : IsFiltration F) (T : Ω → WithTop ℝ≥0)
    (hT : IsStopTime F T) :
    MeasurableSet[InformationAtStop F T ⊓ m] {w | T w ≠ ⊤} := by
  constructor
  · apply (WorkerC.stoppedInformationCharacterisation F T hT _).2
    intro t
    have he : {w | T w ≠ ⊤} ∩ {w | T w ≤ (t : WithTop ℝ≥0)} =
        {w | T w ≤ (t : WithTop ℝ≥0)} := by
      ext w
      exact ⟨fun hw => hw.2, fun hw => ⟨(hw.trans_lt (WithTop.coe_lt_top t)).ne, hw⟩⟩
    rw [he]
    exact hT t
  · have hTm : Measurable T := by
      apply measurable_of_Iic
      intro z
      by_cases ht : z = ⊤
      · subst z
        simp
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ht
        rw [← ht]
        exact hF.2 t _ (hT t)
    exact (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl.preimage hTm

/-- Sampling a continuous increasing clock strictly before a stop recovers
its stopped value, including the terminal supremum at infinity. -/
noncomputable def stoppedClock {Ω : Type} (W : ℝ≥0 → Ω → ℝ≥0)
    (T : Ω → WithTop ℝ≥0) (w : Ω) : ℝ≥0∞ :=
  ⨆ q : ℚ, if ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0) < T w then
    (W (Real.toNNReal q) w : ℝ≥0∞) else 0

theorem stoppedClock_measurable {Ω : Type} [m : MeasurableSpace Ω]
    (F : ℝ≥0 → MeasurableSpace Ω) (hF : IsFiltration F)
    (W : ℝ≥0 → Ω → ℝ≥0) (hW : ∀ t, Measurable[F t] (W t))
    (T : Ω → WithTop ℝ≥0) (hT : IsStopTime F T) :
    Measurable[InformationAtStop F T ⊓ m] (stoppedClock W T) := by
  classical
  apply Measurable.iSup
  intro q
  let v := Real.toNNReal q
  let Y (w : Ω) : ℝ≥0∞ := if (v : WithTop ℝ≥0) < T w then (W v w : ℝ≥0∞) else 0
  change Measurable[InformationAtStop F T ⊓ m] Y
  have hev : MeasurableSet[F v] {w | (v : WithTop ℝ≥0) < T w} := by
    simpa only [Set.compl_setOf, not_le] using (hT v).compl
  have hY : Measurable[F v] Y :=
    Measurable.ite hev (hW v).coe_nnreal_ennreal measurable_const
  intro B hB
  constructor
  · apply (WorkerC.stoppedInformationCharacterisation F T hT _).2
    intro t
    by_cases hvt : v ≤ t
    · exact ((hY.mono (hF.1 hvt) le_rfl) hB).inter (hT t)
    · have hy0 (w : Ω) (hw : T w ≤ (t : WithTop ℝ≥0)) : Y w = 0 := by
        have hle : T w ≤ (v : WithTop ℝ≥0) :=
          hw.trans (WithTop.coe_le_coe.mpr (le_of_not_ge hvt))
        exact if_neg (not_lt_of_ge hle)
      by_cases h0 : (0 : ℝ≥0∞) ∈ B
      · have he : Y ⁻¹' B ∩ {w | T w ≤ (t : WithTop ℝ≥0)} =
            {w | T w ≤ (t : WithTop ℝ≥0)} := by
          ext w
          exact ⟨fun hw => hw.2, fun hw => ⟨by simpa [hy0 w hw] using h0, hw⟩⟩
        rw [he]
        exact hT t
      · have he : Y ⁻¹' B ∩ {w | T w ≤ (t : WithTop ℝ≥0)} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro w hw
          have hmem : Y w ∈ B := hw.1
          exact h0 (hy0 w hw.2 ▸ hmem)
        rw [he]
        exact (@MeasurableSet.empty Ω (F t))
  · exact (hY.mono (hF.2 v) le_rfl) hB

theorem stoppedClock_finite {Ω : Type} (W : ℝ≥0 → Ω → ℝ≥0)
    (T : Ω → WithTop ℝ≥0) (w : Ω) (t : ℝ≥0) (ht : T w = (t : WithTop ℝ≥0))
    (hm : Monotone (fun v => W v w)) (hc : Continuous (fun v => W v w))
    (hz : W 0 w = 0) : stoppedClock W T w = (W t w : ℝ≥0∞) := by
  refine le_antisymm (iSup_le fun q => ?_) ?_
  · split_ifs with hq
    · rw [ht] at hq
      exact ENNReal.coe_le_coe.mpr (hm (WithTop.coe_lt_coe.mp hq).le)
    · exact bot_le
  by_cases hzero : t = 0
  · subst t
    simp [hz]
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr hzero⟩
  have hlim : Tendsto (fun v => (W v w : ℝ≥0∞)) (𝓝[<] t) (𝓝 (W t w : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp hc).continuousWithinAt
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hvt : (v : ℝ) < (t : ℝ) := by exact_mod_cast (show v < t from hv)
  obtain ⟨q, hvq, hqt⟩ := exists_rat_btwn hvt
  have hq0 := (NNReal.coe_nonneg v).trans hvq.le
  have hvq' : v < Real.toNNReal q := by
    change (v : ℝ) < (Real.toNNReal q : ℝ)
    rwa [Real.coe_toNNReal q hq0]
  have hqt' : Real.toNNReal q < t := by
    change (Real.toNNReal q : ℝ) < (t : ℝ)
    rwa [Real.coe_toNNReal q hq0]
  have hqa : ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0) < T w := by
    rw [ht]
    exact WithTop.coe_lt_coe.mpr hqt'
  apply (ENNReal.coe_le_coe.mpr (hm hvq'.le)).trans
  calc
    (W (Real.toNNReal q) w : ℝ≥0∞) =
        (if ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0) < T w then
          (W (Real.toNNReal q) w : ℝ≥0∞) else 0) := (if_pos hqa).symm
    _ ≤ stoppedClock W T w := by
      change (if ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0) < T w then
        (W (Real.toNNReal q) w : ℝ≥0∞) else 0) ≤ _
      exact le_iSup (fun q' : ℚ => if ((Real.toNNReal q' : ℝ≥0) : WithTop ℝ≥0) < T w then
        (W (Real.toNNReal q') w : ℝ≥0∞) else 0) q

theorem stoppedClock_terminal {Ω : Type} (W : ℝ≥0 → Ω → ℝ≥0)
    (T : Ω → WithTop ℝ≥0) (w : Ω) (ht : T w = ⊤)
    (hm : Monotone (fun v => W v w)) :
    stoppedClock W T w = ⨆ n : ℕ, (W n w : ℝ≥0∞) := by
  simp only [stoppedClock, ht, WithTop.coe_lt_top, if_true]
  apply le_antisymm
  · apply iSup_le
    intro q
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.toNNReal q)
    exact (ENNReal.coe_le_coe.mpr (hm hn.le)).trans
      (le_iSup (fun j : ℕ => (W j w : ℝ≥0∞)) n)
  · apply iSup_le
    intro n
    simpa only [Rat.cast_natCast, Real.toNNReal_natCast] using
      (le_iSup (fun q : ℚ => (W (Real.toNNReal q) w : ℝ≥0∞)) (n : ℚ))

theorem terminal_increment (W : ℝ≥0 → ℝ≥0) (hm : Monotone W) (t K : ℝ≥0)
    (hc : ∀ n : ℕ, W n ≤ K) :
    (⨆ n : ℕ, ((W (t+n) - W t : ℝ≥0) : ℝ≥0∞)).toReal =
      (⨆ n : ℕ, (W n : ℝ≥0∞)).toReal - (W t : ℝ) := by
  have hsup : (⨆ n : ℕ, (W (t+n) : ℝ≥0∞)) = ⨆ n : ℕ, (W n : ℝ≥0∞) := by
    apply le_antisymm
    · apply iSup_le
      intro n
      obtain ⟨j, hj⟩ := exists_nat_gt (t+n)
      exact (ENNReal.coe_le_coe.mpr (hm hj.le)).trans
        (le_iSup (fun j : ℕ => (W j : ℝ≥0∞)) j)
    · apply iSup_le
      intro n
      exact (ENNReal.coe_le_coe.mpr (hm (le_add_of_nonneg_left (show 0 ≤ t from zero_le)))).trans
        (le_iSup (fun j : ℕ => (W (t+j) : ℝ≥0∞)) n)
  have hle : (W t : ℝ≥0∞) ≤ ⨆ n : ℕ, (W n : ℝ≥0∞) := by
    obtain ⟨j, hj⟩ := exists_nat_gt t
    exact (ENNReal.coe_le_coe.mpr (hm hj.le)).trans
      (le_iSup (fun j : ℕ => (W j : ℝ≥0∞)) j)
  have hfin : (⨆ n : ℕ, (W n : ℝ≥0∞)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (iSup_le fun n => ENNReal.coe_le_coe.mpr (hc n))
  simp only [ENNReal.coe_sub, ← ENNReal.iSup_sub, hsup, ENNReal.toReal_sub_of_le hle hfin,
    ENNReal.coe_toReal]

/-- Endpoint differences have the strong measurability required of a
reward by the variance theorem, on the globally ordered stopped versions. -/
theorem observed_difference {Ω : Type} [m : MeasurableSpace Ω]
    (F : ℝ≥0 → MeasurableSpace Ω) (hF : IsFiltration F)
    (W : ℝ≥0 → Ω → ℝ≥0) (hW : ∀ t, Measurable[F t] (W t))
    (T : ℕ → Ω → WithTop ℝ≥0) (hT : ∀ i, IsStopTime F (T i)) (K i : ℕ) :
    StronglyMeasurable[rowFiltration (m := m) F T hT K (i+1)]
      (fun w => (stoppedClock W (suffixStop T K (i+1)) w).toReal -
        (stoppedClock W (suffixStop T K i) w).toReal) := by
  have hm (j : ℕ) : Measurable[rowFiltration (m := m) F T hT K j]
      (fun w => (stoppedClock W (suffixStop T K j) w).toReal) :=
    ENNReal.measurable_toReal.comp
      (stoppedClock_measurable F hF W hW _ (suffixStop_isStop F T hT K j))
  exact ((hm (i+1)).sub ((hm i).mono ((rowFiltration (m := m) F T hT K).mono (Nat.le_succ i))
    le_rfl)).stronglyMeasurable

theorem inverse_mono (c : ℝ≥0 → ℝ≥0) :
    Monotone (fun r => inverseLocalTime (fun t (_ : Unit) => c t) r ()) := by
  intro r s hrs
  exact sInf_le_sInf (Set.image_mono fun t ht => lt_of_le_of_lt hrs ht)

theorem inverse_top_iff (c : ℝ≥0 → ℝ≥0) (r : ℝ≥0) :
    inverseLocalTime (fun t (_ : Unit) => c t) r () = ⊤ ↔ ∀ t, c t ≤ r := by
  constructor
  · intro htop t
    by_contra h
    have hcross : r < c t := lt_of_not_ge h
    have hle : inverseLocalTime (fun t (_ : Unit) => c t) r () ≤ (t : WithTop ℝ≥0) :=
      sInf_le ⟨t, hcross, rfl⟩
    rw [htop] at hle
    exact (not_le_of_gt (WithTop.coe_lt_top t)) hle
  · intro h
    have he : {t : ℝ≥0 | r < c t} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun t => not_lt_of_ge (h t)
    change sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | r < c t}) = ⊤
    rw [he, Set.image_empty]
    exact sInf_empty

theorem value_at_inverse (c : ℝ≥0 → ℝ≥0) (hm : Monotone c) (hc : Continuous c)
    (hz : c 0 = 0) (r t : ℝ≥0)
    (h : inverseLocalTime (fun v (_ : Unit) => c v) r () = (t : WithTop ℝ≥0)) : c t = r := by
  have he := WorkerC.continuousClockInverseInterval (fun v (_ : Unit) => c v)
    () hm hc hz r t h
  apply le_antisymm
  · apply le_of_not_gt
    intro hlt
    have ht : t ∈ {v : ℝ≥0 | r < c v} := hlt
    rw [he] at ht
    exact (lt_irrefl t) ht
  · have hlim : Tendsto c (𝓝[>] t) (𝓝 (c t)) := hc.continuousWithinAt
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hmem : v ∈ {u : ℝ≥0 | r < c u} := by rwa [he]
    exact (show r < c v from hmem).le

/-- Starting at a finite common inverse, crossing another level takes the
difference of the two inverse times. Flat intervals are permitted. -/
theorem inverse_shift_finite (c : ℝ≥0 → ℝ≥0) (hm : Monotone c) (hc : Continuous c)
    (hz : c 0 = 0) (s d t u : ℝ≥0)
    (ht : inverseLocalTime (fun v (_ : Unit) => c v) s () = (t : WithTop ℝ≥0))
    (hut : inverseLocalTime (fun v (_ : Unit) => c v) (s + d) () = (u : WithTop ℝ≥0))
    (hct : c t = s) :
    inverseLocalTime (fun v (_ : Unit) => c (t+v) - c t) d () =
      ((u - t : ℝ≥0) : WithTop ℝ≥0) := by
  have htu : t ≤ u := by
    have h := inverse_mono c (show s ≤ s + d from le_add_of_nonneg_right (show 0 ≤ d from zero_le))
    change inverseLocalTime (fun v (_ : Unit) => c v) s () ≤
      inverseLocalTime (fun v (_ : Unit) => c v) (s+d) () at h
    rw [ht, hut] at h
    exact WithTop.coe_le_coe.mp h
  have hset := WorkerC.continuousClockInverseInterval (fun v (_ : Unit) => c v)
    () hm hc hz (s + d) u hut
  have hcross (v : ℝ≥0) : s + d < c (t+v) ↔ u < t+v := by
    change t+v ∈ {j : ℝ≥0 | s+d < c j} ↔ t+v ∈ Ioi u
    rw [hset]
  have he : {v : ℝ≥0 | d < c (t+v) - c t} = Ioi (u-t) := by
    ext v
    change d < c (t+v) - c t ↔ u-t < v
    rw [hct, lt_tsub_iff_left, hcross, tsub_lt_iff_left htu]
  unfold inverseLocalTime
  rw [he, ← WithTop.coe_sInf' Set.nonempty_Ioi bddBelow_Ioi, csInf_Ioi]

/-- When the next level is beyond the lifetime, the shifted inverse is also infinite. -/
theorem inverse_shift_terminal (c : ℝ≥0 → ℝ≥0) (s d t : ℝ≥0) (hct : c t = s)
    (h : inverseLocalTime (fun v (_ : Unit) => c v) (s+d) () = ⊤) :
    inverseLocalTime (fun v (_ : Unit) => c (t+v) - c t) d () = ⊤ := by
  apply (inverse_top_iff _ d).2
  intro v
  rw [hct, tsub_le_iff_left]
  exact (inverse_top_iff c (s+d)).1 h (t+v)

/-- Both endpoint formulas of a measurable shifted reward give the actual
increment of the stopped coordinate, also in the final partial interval. -/
theorem endpoint_increment {Ω : Type} (W : ℝ≥0 → Ω → ℝ≥0) (S T : Ω → WithTop ℝ≥0)
    (w : Ω) (hw : Monotone (fun u => W u w)) (hwc : Continuous (fun u => W u w))
    (hwz : W 0 w = 0) (c : ℝ≥0 → ℝ≥0) (hwm : ∀ u, W u w ≤ c u)
    (hm : Monotone c) (hc : Continuous c) (hz : c 0 = 0)
    (s d t : ℝ≥0) (hs : S w = (t : WithTop ℝ≥0))
    (his : inverseLocalTime (fun u (_ : Unit) => c u) s () = S w)
    (hit : inverseLocalTime (fun u (_ : Unit) => c u) (s+d) () = T w)
    (reward : ℝ)
    (hf : ∀ u : ℝ≥0, inverseLocalTime (fun v (_ : Unit) => c (t+v) - c t) d () =
      (u : WithTop ℝ≥0) → reward = ((W (t+u) w - W t w : ℝ≥0) : ℝ))
    (ht : inverseLocalTime (fun v (_ : Unit) => c (t+v) - c t) d () = ⊤ →
      reward = (⨆ n : ℕ, ((W (t+n) w - W t w : ℝ≥0) : ℝ≥0∞)).toReal) :
    (stoppedClock W T w).toReal - (stoppedClock W S w).toReal = reward := by
  rw [stoppedClock_finite W S w t hs hw hwc hwz, ENNReal.coe_toReal]
  have hcs := value_at_inverse c hm hc hz s t (his.trans hs)
  by_cases htop : T w = ⊤
  · have hnext := hit.trans htop
    have hcap (n : ℕ) : W n w ≤ s+d :=
      (hwm n).trans ((inverse_top_iff c (s+d)).1 hnext n)
    rw [stoppedClock_terminal W T w htop hw, ht (inverse_shift_terminal c s d t hcs hnext)]
    exact (terminal_increment (fun u => W u w) hw t (s+d) hcap).symm
  · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp htop
    have hnext := hit.trans hu.symm
    have htu : t ≤ u := by
      have hcompare := inverse_mono c (show s ≤ s+d from le_add_of_nonneg_right zero_le)
      change inverseLocalTime (fun u (_ : Unit) => c u) s () ≤
        inverseLocalTime (fun u (_ : Unit) => c u) (s+d) () at hcompare
      rw [his, hs, hnext] at hcompare
      exact WithTop.coe_le_coe.mp hcompare
    rw [stoppedClock_finite W T w u hu.symm hw hwc hwz, ENNReal.coe_toReal,
      hf (u-t) (inverse_shift_finite c hm hc hz s d t u (his.trans hs) hnext hcs),
      add_tsub_cancel_of_le htu, NNReal.coe_sub (hw htu)]

/-- Test the stopped law against a real coordinate. The conditional mean is
the original reward mean on the predictable event on which the stop lives. -/
theorem mean_from_stopped_law {Ω α : Type} [m : MeasurableSpace Ω]
    [MeasurableSpace α] (P : Measure Ω) [IsFiniteMeasure P]
    (G : MeasurableSpace Ω) (hG : G ≤ m)
    (alive : Set Ω) (ha : MeasurableSet[G] alive)
    (V Z : Ω → α) (hV : Measurable[m] V) (hZ : Measurable[m] Z)
    (p : α → ℝ) (hp : StronglyMeasurable p)
    (hI : Integrable (alive.indicator (fun w => p (V w))) P)
    (hLaw : ∀ H : Set Ω, MeasurableSet[G] H →
      letI : MeasurableSpace Ω := m
      (P.restrict (H ∩ alive)).map V = P (H ∩ alive) • P.map Z) :
    P[alive.indicator (fun w => p (V w)) | G] =ᵐ[P]
      alive.indicator (fun _ => ∫ w, p (Z w) ∂P) := by
  classical
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hG hI
  · intro H _ _
    exact ((integrable_const _).indicator (hG alive ha)).integrableOn
  · intro H hH _
    rw [setIntegral_indicator (hG alive ha), setIntegral_indicator (hG alive ha),
      setIntegral_const, smul_eq_mul]
    have h := congrArg (fun ν : Measure α => ∫ x, p x ∂ν) (hLaw H hH)
    rw [integral_map_of_stronglyMeasurable hV hp, integral_smul_measure,
      integral_map_of_stronglyMeasurable hZ hp, smul_eq_mul] at h
    exact h.symm
  · exact (stronglyMeasurable_const.indicator ha).aestronglyMeasurable

/-- This applies to the two real coordinates of the joint reward map in
`hRewardMapAt`. The map identity needs to be tested only on stopped events. -/
theorem mean_at_stop {Ω α : Type} [m : MeasurableSpace Ω]
    [MeasurableSpace α] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℝ≥0 → MeasurableSpace Ω) (hF : IsFiltration F) (T : Ω → WithTop ℝ≥0)
    (hT : IsStopTime F T) (V Z : Ω → α) (hV : Measurable V) (hZ : Measurable Z)
    (p : α → ℝ) (hp : StronglyMeasurable p)
    (hI : Integrable ({w | T w ≠ ⊤}.indicator (fun w => p (V w))) P)
    (hLaw : ∀ H : Set Ω, MeasurableSet[InformationAtStop F T] H →
      letI : MeasurableSpace Ω := m
      (P.restrict {w | w ∈ H ∧ T w ≠ ⊤}).map V =
        P {w | w ∈ H ∧ T w ≠ ⊤} • P.map Z) :
    P[{w | T w ≠ ⊤}.indicator (fun w => p (V w)) | InformationAtStop F T ⊓ m] =ᵐ[P]
      {w | T w ≠ ⊤}.indicator (fun _ => ∫ w, p (Z w) ∂P) :=
  mean_from_stopped_law (m := m) (G := InformationAtStop F T ⊓ m) P inf_le_right
    {w | T w ≠ ⊤} (alive_measurable F hF T hT) V Z hV hZ p hp hI
    (fun H hH => hLaw H hH.1)

/-- A backwards-minimum stopping time is below the chosen version
pointwise. Its stopped events can therefore be tested in the given law.
Its alive event can be substituted under the measure by almost-sure equality. -/
theorem mean_on_row {Ω α : Type} [m : MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℝ≥0 → MeasurableSpace Ω) (hF : IsFiltration F) (T : ℕ → Ω → WithTop ℝ≥0)
    (hT : ∀ i, IsStopTime F (T i)) (hord : ∀ᵐ w ∂P, Monotone (fun i => T i w))
    (K i : ℕ) (hi : i ≤ K)
    (V Z : Ω → α) (hV : Measurable V) (hZ : Measurable Z)
    (p : α → ℝ) (hp : StronglyMeasurable p)
    (hI : Integrable ({w | suffixStop T K i w ≠ ⊤}.indicator (fun w => p (V w))) P)
    (hLaw : ∀ H : Set Ω, MeasurableSet[InformationAtStop F (T i)] H →
      letI : MeasurableSpace Ω := m
      (P.restrict {w | w ∈ H ∧ T i w ≠ ⊤}).map V =
        P {w | w ∈ H ∧ T i w ≠ ⊤} • P.map Z) :
    P[{w | suffixStop T K i w ≠ ⊤}.indicator (fun w => p (V w)) | rowFiltration (m := m) F T hT K i]
      =ᵐ[P] {w | suffixStop T K i w ≠ ⊤}.indicator (fun _ => ∫ w, p (Z w) ∂P) := by
  apply mean_from_stopped_law (m := m) (G := rowFiltration (m := m) F T hT K i) P ((rowFiltration (m := m) F T hT K).le i)
    {w | suffixStop T K i w ≠ ⊤} (alive_measurable F hF _ (suffixStop_isStop F T hT K i))
    V Z hV hZ p hp hI
  intro H hH
  have he : {w | w ∈ H ∧ suffixStop T K i w ≠ ⊤} =ᵐ[P]
      {w | w ∈ H ∧ T i w ≠ ⊤} := by
    filter_upwards [suffixStop_ae P T hord K i hi] with w hw
    change (w ∈ H ∧ suffixStop T K i w ≠ ⊤) = (w ∈ H ∧ T i w ≠ ⊤)
    rw [hw]
  change Measure.map V (P.restrict {w | w ∈ H ∧ suffixStop T K i w ≠ ⊤}) =
    P {w | w ∈ H ∧ suffixStop T K i w ≠ ⊤} • Measure.map Z P
  rw [Measure.restrict_congr_set he, measure_congr he]
  exact hLaw H (stoppedInfo_mono F _ _ (suffixStop_isStop F T hT K i)
    (hT i) (suffixStop_le T K i hi) H hH.1)

/-- Each mesh row uses its own discrete filtration. The two coordinates
will use the same alive weight and the same number of intervals. -/
structure Coordinate {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Filtration ℕ m) (width rate : ℕ → ℝ)
    (weight : ℕ → ℕ → Ω → ℝ) where
  reward : ℕ → ℕ → Ω → ℝ
  rewardLp : ∀ n i, MemLp (reward n i) 2 P
  meanLp : ∀ n i, MemLp (fun w => rate n * weight n i w) 2 P
  observed : ∀ n i, StronglyMeasurable[F n (i+1)] (reward n i)
  predictable : ∀ n i, StronglyMeasurable[F n i] (fun w => rate n * weight n i w)
  mean : ∀ n i, P[reward n i | F n i] =ᵐ[P] fun w => rate n * weight n i w
  bounded : ∀ n i, ∀ᵐ w ∂P, 0 ≤ reward n i w ∧ reward n i w ≤ width n

/-- Summable widths bound the sum of the integrated squared errors.
Tonelli then gives almost-sure convergence along every mesh width. -/
theorem count_limit {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {F : ℕ → Filtration ℕ m} {width rate : ℕ → ℝ} {weight : ℕ → ℕ → Ω → ℝ}
    (J : Coordinate P F width rate weight)
    (hwidth : ∀ n, 0 ≤ width n) (hsum : Summable width)
    (length : ℕ → ℕ) (K : ℝ) (hcap : ∀ n, (length n : ℝ) * width n ≤ K)
    (U : Ω → ℝ)
    (hU : ∀ᵐ w ∂P,
      Tendsto (fun n => ∑ i ∈ Finset.range (length n), J.reward n i w) atTop (𝓝 (U w))) :
    ∀ᵐ w ∂P, Tendsto (fun n => rate n * ∑ i ∈ Finset.range (length n), weight n i w)
      atTop (𝓝 (U w)) := by
  classical
  let error (n : ℕ) (w : Ω) : ℝ :=
    ∑ i ∈ Finset.range (length n), (J.reward n i w - rate n * weight n i w)
  have hLp (n : ℕ) : MemLp (error n) 2 P := by
    exact memLp_finsetSum (Finset.range (length n))
      fun i _ => (J.rewardLp n i).sub (J.meanLp n i)
  have hInt (n : ℕ) : Integrable (fun w => (error n w)^2) P :=
    (hLp n).integrable_sq
  have hsecond (n : ℕ) : (∫ w, (error n w)^2 ∂P) ≤ width n * K := by
    have htotalLp : MemLp
        (fun w => ∑ i ∈ Finset.range (length n), J.reward n i w) 2 P :=
      memLp_finsetSum (Finset.range (length n)) fun i _ => J.rewardLp n i
    have hle : ∀ᵐ w ∂P, (∑ i ∈ Finset.range (length n), J.reward n i w) ≤ K := by
      filter_upwards [ae_all_iff.mpr (J.bounded n)] with w hw
      calc
        _ ≤ ∑ _i ∈ Finset.range (length n), width n :=
          Finset.sum_le_sum fun i _ => (hw i).2
        _ = (length n : ℝ) * width n := by simp [nsmul_eq_mul]
        _ ≤ K := hcap n
    have htotal : (∫ w, ∑ i ∈ Finset.range (length n), J.reward n i w ∂P) ≤ K := by
      simpa using integral_mono_ae (htotalLp.integrable (by norm_num)) (integrable_const K) hle
    have hvar := Kyprianou.Ch06.boundedPredictableRewardSumVariance P (F n) (J.reward n)
      (fun i w => rate n * weight n i w) (width n) (length n)
      (J.rewardLp n) (J.meanLp n) (J.observed n) (J.predictable n) (J.mean n) (J.bounded n)
    exact hvar.trans (mul_le_mul_of_nonneg_left htotal (hwidth n))
  let q (n : ℕ) (w : Ω) := ENNReal.ofReal ((error n w)^2)
  have hq (n : ℕ) : AEMeasurable (q n) P := (hInt n).1.aemeasurable.ennreal_ofReal
  have hqi (n : ℕ) : (∫⁻ w, q n w ∂P) = ENNReal.ofReal (∫ w, (error n w)^2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (hInt n) (Eventually.of_forall fun w => sq_nonneg _)).symm
  have hmass : (∫⁻ w, ∑' n, q n w ∂P) ≠ ⊤ := by
    rw [lintegral_tsum hq]
    apply ne_top_of_le_ne_top ((hsum.mul_right K).tsum_ofReal_ne_top)
    exact ENNReal.tsum_le_tsum fun n => (hqi n).le.trans (ENNReal.ofReal_le_ofReal (hsecond n))
  have hqfinite := ae_lt_top' (AEMeasurable.tsum hq) hmass
  filter_upwards [hqfinite, hU] with w hqfin hw
  have hsq : Summable fun n => (error n w)^2 := by
    simpa only [q, ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hqfin.ne
  have herror : Tendsto (fun n => error n w) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hs : Tendsto (Real.sqrt ∘ fun n => (error n w)^2) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq.tendsto_atTop_zero
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using hs
  have ht := hw.sub herror
  simpa [error, Finset.sum_sub_distrib, ← Finset.mul_sum] using ht

/-- The integral ratio at one reference observation works simultaneously at
every observation in a countable family, including all dyadic levels. -/
theorem common_ratio {Ω ι : Type} [m : MeasurableSpace Ω] [Countable ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {F : ℕ → Filtration ℕ m} {width mL mA : ℕ → ℝ} {alive : ℕ → ℕ → Ω → ℝ}
    (L : Coordinate P F width mL alive) (A : Coordinate P F width mA alive)
    (hwidth : ∀ n, 0 ≤ width n) (hsum : Summable width)
    (length : ι → ℕ → ℕ) (K : ι → ℝ)
    (hcap : ∀ r n, (length r n : ℝ) * width n ≤ K r)
    (U V : ι → Ω → ℝ)
    (hU : ∀ r, ∀ᵐ w ∂P,
      Tendsto (fun n => ∑ i ∈ Finset.range (length r n), L.reward n i w) atTop (𝓝 (U r w)))
    (hV : ∀ r, ∀ᵐ w ∂P,
      Tendsto (fun n => ∑ i ∈ Finset.range (length r n), A.reward n i w) atTop (𝓝 (V r w)))
    (r₀ : ι) (hpos : 0 < P {w | 0 < U r₀ w})
    (hn : ∀ᵐ w ∂P, 0 ≤ V r₀ w) (hmean : 0 < ∫ w, U r₀ w ∂P) :
    ∃ a : ℝ≥0, ∀ᵐ w ∂P, ∀ r, V r w = (a : ℝ) * U r w := by
  let count (r : ι) (n : ℕ) (w : Ω) := ∑ i ∈ Finset.range (length r n), alive n i w
  have hL (r : ι) := count_limit P L hwidth hsum (length r) (K r) (hcap r) (U r) (hU r)
  have hA (r : ι) := count_limit P A hwidth hsum (length r) (K r) (hcap r) (V r) (hV r)
  have hratio (r : ι) :=
    Kyprianou.Ch06.commonCountLimitProportionality P mL mA (count r₀) (count r)
      (U r₀) (V r₀) (U r) (V r) ((hL r₀).and (hA r₀)) ((hL r).and (hA r))
      hpos hn hmean
  exact ⟨⟨_, (hratio r₀).1⟩, ae_all_iff.mpr fun r => (hratio r).2⟩

end Kyprianou.Ch06.InverseMesh74de

set_option maxHeartbeats 1000000 in
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hClosedRegular : IsRegularFor P X 0 (Set.Ici 0))
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hNegativeIrregular : IsIrregularFor P X 0 (Set.Iio 0)) :
    ∃ a : NNReal,
      (∀ᵐ omega ∂P, ∀ t : NNReal,
      (∫ s in Set.Icc (0 : NNReal) t,
        if X s omega = runningMaximum X s omega
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real))))) =
          (a : Real) * (L t omega : Real)) := by
  classical
  let mu := Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
  have hAtom (x : NNReal) : mu {x} = 0 := by
    have hm : Measurable Real.toNNReal := by fun_prop
    have hpre : Real.toNNReal ⁻¹' ({x} : Set NNReal) ∩ Ici (0 : Real) = {(x : Real)} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici]
      constructor
      · rintro ⟨hy, h0⟩
        have h := congrArg (fun z : NNReal => (z : Real)) hy
        simpa [Real.coe_toNNReal y h0] using h
      · intro hy
        subst y
        exact ⟨Real.toNNReal_coe, NNReal.coe_nonneg x⟩
    rw [Measure.map_apply hm (measurableSet_singleton x)]
    rw [Measure.restrict_apply (hm (measurableSet_singleton x)), hpre]
    exact measure_singleton _
  letI : NullSingletonClass mu := ⟨hAtom⟩
  obtain ⟨A, hAadapt, hAprops, hAocc, hAint⟩ :=
    Kyprianou.Ch06.WorkerC.adaptedContinuousOccupationClock P F X L hX hL
  have hApath : ∀ w, A 0 w = 0 ∧ Monotone (fun t => A t w) ∧
      Continuous (fun t => A t w) := by
    intro w
    exact ⟨(hAprops w).1, (hAprops w).2.1, (hAprops w).2.2.continuous⟩
  have hAsupport := Kyprianou.Ch06.WorkerC.occupationClockSupport
    P X hX hNegativeIrregular A hApath hAocc
  have hAreg := Kyprianou.Ch06.WorkerC.occupationClockRawRegeneration
    P F X L A hX hL.2.2.2.2
    (fun w => ⟨(hAprops w).1, (hAprops w).2.1⟩) hAocc
  have hAnonzero : ∃ t : NNReal, 0 < P {w | A t w ≠ 0} := by
    refine ⟨1, ?_⟩
    by_contra hn
    have hz : P {w | A 1 w ≠ 0} = 0 := by
      exact le_antisymm (le_of_not_gt hn) bot_le
    have hzero : ∀ᵐ w ∂P, A 1 w = 0 := by
      rw [ae_iff]
      simpa [ne_eq] using hz
    have hFalse : ∀ᵐ w ∂P, False := by
      filter_upwards [hzero, hAsupport.2] with w hw0 hwpos
      have hpos := hwpos 1 (by norm_num)
      rw [hw0] at hpos
      exact (lt_irrefl 0) hpos
    have hUniv : P Set.univ = 0 := by
      have h := ae_iff.mp hFalse
      simpa using h
    rw [measure_univ] at hUniv
    norm_num at hUniv
  have hA : IsContinuousLocalTimeAtMaximum P F X A := by
    refine ⟨hL.1, hAadapt, ?_, hAnonzero, hAreg⟩
    filter_upwards [hAsupport.1] with w hs
    exact ⟨(hAprops w).2.2.continuous, (hAprops w).2.1,
      (hAprops w).1, hs⟩
  -- Lift the local-time triple to a measurable joint occupation path.  The
  -- linked inverse-mesh law can then be pushed through this map.
  let path := NNReal → Real × Real × NNReal
  let rewardPath := NNReal → Real × Real × (NNReal × NNReal)
  let raw : path → (NNReal → Real) := fun z t => (z t).1
  have hraw : Measurable raw := measurable_pi_lambda _ fun t => (measurable_pi_apply t).fst
  choose H hH hHE using fun t =>
    Kyprianou.Ch06.WorkerC3.maximumOccupationRawPathFunctional t
  let G : path → rewardPath := fun z t =>
    ((z t).1, (z t).2.1, ((z t).2.2, (H t (raw z)).toNNReal))
  have hG : Measurable G := measurable_pi_lambda _ fun t =>
    (measurable_pi_apply t).fst.prodMk
      ((measurable_pi_apply t).snd.fst.prodMk
        ((measurable_pi_apply t).snd.snd.prodMk
          (ENNReal.measurable_toNNReal.comp ((hH t).comp hraw))))
  have hCad : ∀ᵐ w ∂P,
      ProbabilityTheory.IsCadlag (fun t : NNReal => X t w) := by
    filter_upwards [hX.2.2.2.2] with w hw
    intro t
    rcases hw t with ⟨hright, hleft⟩
    refine ⟨hright, ?_⟩
    rcases hleft with ht | hlim
    · subst t
      refine ⟨X 0 w, ?_⟩
      have hempty : Set.Iio (0 : NNReal) = ∅ := by
        ext u
        simp
      simp [hempty]
    · exact hlim
  have hGoriginal : ∀ᵐ w ∂P,
      G (OriginalLocalTimeTriple X L w) =
        (fun t => (X t w, drawdown X t w, (L t w - L 0 w, A t w))) := by
    filter_upwards [hCad, hAocc] with w hc hocc
    funext t
    have hRaw : raw (OriginalLocalTimeTriple X L w) = fun u => X u w := by
      funext u
      rfl
    have hOccContact : (A t w : ENNReal) =
        mu ({s | (fun u => X u w) s =
          runningMaximum (fun u (_ : Unit) => X u w) s ()} ∩ Icc 0 t) := by
      simpa [MaximumContactTimes, runningMaximum] using hocc t
    have hE : H t (raw (OriginalLocalTimeTriple X L w)) = (A t w : ENNReal) := by
      rw [hRaw, hHE t _ hc, ← hOccContact]
    change (X t w, drawdown X t w,
      (L t w - L 0 w, (H t (raw (OriginalLocalTimeTriple X L w))).toNNReal)) = _
    rw [hE]
    simp
  -- reduce to A = a • L
  suffices hAL : ∃ a : NNReal, ∀ᵐ omega ∂P, ∀ t : NNReal, (A t omega : Real) = (a : Real) * (L t omega : Real) by
    obtain ⟨a, ha⟩ := hAL
    refine ⟨a, ?_⟩
    filter_upwards [hAint, ha] with omega hI hAeq t
    rw [← hI t, hAeq t]
  -- common clock
  let C : NNReal → Omega → NNReal := fun t w => L t w + A t w
  -- The positive-contact tail is needed at every finite inverse mesh level.
  have hTail (r : NNReal) : ∀ᵐ w ∂P, ∀ a : NNReal,
      inverseLocalTime C r w < (a : WithTop NNReal) →
      0 < mu (MaximumContactTimes X w ∩ Ioo ((inverseLocalTime C r w).untopD 0) a) := by
    obtain ⟨T, _, hTE, htail⟩ :=
      Kyprianou.Ch06.WorkerC3.commonClockInversePositiveOccupationTail
        P F X L A hX hL.1 hL hA hNegativeIrregular r
    filter_upwards [hTE, htail] with w hTw htailw
    intro a hInv
    have hT : T w < (a : WithTop NNReal) := by simpa [C, hTw] using hInv
    have hpos := htailw a hT
    simpa [C, hTw, mu] using hpos
  -- Select the stopped-path versions simultaneously for every mesh level.
  -- This lets the alive-level arrays below use the exact same regeneration
  -- result at each level, including the terminal partial interval.
  have hMeshExist (r : NNReal) :=
    Kyprianou.Ch06.WorkerC.inverseMeshShiftedTripleRegeneration
      P (μ := mu) F X L A hX hL hA r (hTail r)
  let Tmesh (r : NNReal) := Classical.choose (hMeshExist r)
  have hMeshTSpec (r : NNReal) := Classical.choose_spec (hMeshExist r)
  let Vmesh (r : NNReal) := Classical.choose (hMeshTSpec r)
  have hMeshVSpec (r : NNReal) := Classical.choose_spec (hMeshTSpec r)
  let Zmesh (r : NNReal) := Classical.choose (hMeshVSpec r)
  have hMeshSpec (r : NNReal) := Classical.choose_spec (hMeshVSpec r)
  let pathClock : rewardPath → NNReal → NNReal := fun z t =>
    (z t).2.2.1 + (z t).2.2.2
  have hPathClockMeas (t : NNReal) : Measurable (fun z => pathClock z t) := by
    change Measurable (fun z : rewardPath => (z t).2.2.1 + (z t).2.2.2)
    fun_prop
  let rationalPathInverse (r : NNReal) (z : rewardPath) : WithTop NNReal :=
    ⨅ q : ℚ,
      if r < pathClock z (Real.toNNReal q) then
        (Real.toNNReal q : WithTop NNReal) else ⊤
  have hRationalPathInverseMeas (r : NNReal) :
      Measurable (fun z => rationalPathInverse r z) := by
    change Measurable (fun z : rewardPath =>
      ⨅ q : ℚ,
        if r < pathClock z (Real.toNNReal q) then
          (Real.toNNReal q : WithTop NNReal) else ⊤)
    apply Measurable.iInf
    intro q
    apply Measurable.ite
    · exact measurableSet_lt measurable_const (hPathClockMeas (Real.toNNReal q))
    · exact measurable_const
    · exact measurable_const
  obtain ⟨evalRight, hEvalRightMeas, hEvalRight⟩ :=
    Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let pathL : rewardPath → NNReal → Real := fun z t => ((z t).2.2.1 : Real)
  let pathA : rewardPath → NNReal → Real := fun z t => ((z t).2.2.2 : Real)
  have hPathLMeas : Measurable pathL := by
    change Measurable (fun z : rewardPath => fun t => ((z t).2.2.1 : Real))
    fun_prop
  have hPathAMeas : Measurable pathA := by
    change Measurable (fun z : rewardPath => fun t => ((z t).2.2.2 : Real))
    fun_prop
  have hPathEvalLMeas (r : NNReal) :
      Measurable (fun z => evalRight
        (pathL z, (rationalPathInverse r z).untopD 0)) := by
    apply hEvalRightMeas.comp
    exact hPathLMeas.prodMk
      ((WithTop.measurable_untopD 0).comp (hRationalPathInverseMeas r))
  have hPathEvalAMeas (r : NNReal) :
      Measurable (fun z => evalRight
        (pathA z, (rationalPathInverse r z).untopD 0)) := by
    apply hEvalRightMeas.comp
    exact hPathAMeas.prodMk
      ((WithTop.measurable_untopD 0).comp (hRationalPathInverseMeas r))
  let pathTerminalL (z : rewardPath) : ENNReal := ⨆ n : Nat, (z n).2.2.1
  let pathTerminalA (z : rewardPath) : ENNReal := ⨆ n : Nat, (z n).2.2.2
  have hPathTerminalLMeas : Measurable pathTerminalL := by
    apply Measurable.iSup
    intro n
    fun_prop
  have hPathTerminalAMeas : Measurable pathTerminalA := by
    apply Measurable.iSup
    intro n
    fun_prop
  let pathReward (r : NNReal) (z : rewardPath) : Real × Real :=
    if rationalPathInverse r z = ⊤ then
      ((pathTerminalL z).toReal, (pathTerminalA z).toReal) else
      (evalRight (pathL z, (rationalPathInverse r z).untopD 0),
        evalRight (pathA z, (rationalPathInverse r z).untopD 0))
  have hPathRewardMeas (r : NNReal) : Measurable (pathReward r) := by
    apply Measurable.ite
    · exact measurableSet_eq_fun (hRationalPathInverseMeas r) measurable_const
    · exact (ENNReal.measurable_toReal.comp hPathTerminalLMeas).prodMk
        (ENNReal.measurable_toReal.comp hPathTerminalAMeas)
    · exact (hPathEvalLMeas r).prodMk (hPathEvalAMeas r)
  let stopFiltration : NNReal → MeasurableSpace Omega :=
    fun t => ⨅ u : {u : NNReal // t < u}, F u.1
  have hRewardProbFromLaw
      (d : NNReal)
      (T : Omega → WithTop NNReal)
      (V Z : Omega → path)
      (hV : Measurable V) (hZ : Measurable Z)
      (hLaw : ∀ H, MeasurableSet[InformationAtStop stopFiltration T] H →
        (P.restrict {w | w ∈ H ∧ T w ≠ ⊤}).map V =
          P {w | w ∈ H ∧ T w ≠ ⊤} • P.map Z)
      (H : Set Omega)
      (hH : MeasurableSet[InformationAtStop stopFiltration T] H)
      (S : Set (Real × Real)) (hS : MeasurableSet S) :
      P {w | w ∈ H ∧ T w ≠ ⊤ ∧ pathReward d (G (V w)) ∈ S} =
        P {w | w ∈ H ∧ T w ≠ ⊤} *
          P {w | pathReward d (G (Z w)) ∈ S} := by
    have hV' : Measurable (fun w => G (V w)) := hG.comp hV
    have hZ' : Measurable (fun w => G (Z w)) := hG.comp hZ
    have hVcomp : Measurable (G ∘ V) := hG.comp hV
    have hZcomp : Measurable (G ∘ Z) := hG.comp hZ
    have hMap := congrArg (fun ν : Measure path => Measure.map G ν) (hLaw H hH)
    rw [Measure.map_map hG hV, Measure.map_smul, Measure.map_map hG hZ] at hMap
    have hRewardMap := congrArg
      (fun ν : Measure rewardPath => Measure.map (pathReward d) ν) hMap
    rw [Measure.map_map (hPathRewardMeas d) hVcomp, Measure.map_smul,
      Measure.map_map (hPathRewardMeas d) hZcomp] at hRewardMap
    have hleftMapFunction : (pathReward d ∘ G ∘ V) =
        (fun w => pathReward d (G (V w))) := by
      funext w
      rfl
    have hrightMapFunction : (pathReward d ∘ G ∘ Z) =
        (fun w => pathReward d (G (Z w))) := by
      funext w
      rfl
    rw [hleftMapFunction, hrightMapFunction] at hRewardMap
    have h := congrArg (fun ν : Measure (Real × Real) => ν S) hRewardMap
    have hleft : Measurable (fun w => pathReward d (G (V w))) :=
      (hPathRewardMeas d).comp hV'
    have hright : Measurable (fun w => pathReward d (G (Z w))) :=
      (hPathRewardMeas d).comp hZ'
    rw [Measure.map_apply hleft hS,
      Measure.restrict_apply (hS.preimage hleft),
      Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hright hS] at h
    have hleftSet :
        (fun w => pathReward d (G (V w))) ⁻¹' S ∩
          {w | w ∈ H ∧ T w ≠ ⊤} =
        {w | w ∈ H ∧ T w ≠ ⊤ ∧ pathReward d (G (V w)) ∈ S} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
      tauto
    have hrightSet :
        (fun w => pathReward d (G (Z w))) ⁻¹' S =
          {w | pathReward d (G (Z w)) ∈ S} := by
      ext w
      rfl
    rw [hleftSet, hrightSet] at h
    exact h
  have hRewardProbAt
      (s d : NNReal)
      (H : Set Omega)
      (hH : MeasurableSet[InformationAtStop stopFiltration (Tmesh s)] H)
      (S : Set (Real × Real)) (hS : MeasurableSet S) :
      P {w | w ∈ H ∧ Tmesh s w ≠ ⊤ ∧
          pathReward d (G (Vmesh s w)) ∈ S} =
        P {w | w ∈ H ∧ Tmesh s w ≠ ⊤} *
          P {w | pathReward d (G (Zmesh s w)) ∈ S} := by
    rcases hMeshSpec s with ⟨_, _, hVm, hZm, _, _, hLaw⟩
    exact hRewardProbFromLaw d (Tmesh s) (Vmesh s) (Zmesh s)
      hVm hZm (fun H hH => (hLaw H hH).2) H hH S hS
  have hRewardMapAt
      (s r : NNReal)
      (H : Set Omega)
      (hH : MeasurableSet[InformationAtStop stopFiltration (Tmesh s)] H) :
      (P.restrict {w | w ∈ H ∧ Tmesh s w ≠ ⊤}).map
          (fun w => pathReward r (G (Vmesh s w))) =
        P {w | w ∈ H ∧ Tmesh s w ≠ ⊤} •
          P.map (fun w => pathReward r (G (Zmesh s w))) := by
    rcases hMeshSpec s with ⟨_, _, hVm, hZm, _, _, hLaw⟩
    have hbasePath := congrArg
      (fun ν : Measure path => Measure.map G ν)
      (hLaw H hH).2
    rw [Measure.map_map hG hVm, Measure.map_smul,
      Measure.map_map hG hZm] at hbasePath
    have hbase := congrArg
      (fun ν : Measure rewardPath => Measure.map (pathReward r) ν)
      hbasePath
    have hVcomp : Measurable (G ∘ Vmesh s) := hG.comp hVm
    have hZcomp : Measurable (G ∘ Zmesh s) := hG.comp hZm
    rw [Measure.map_map (hPathRewardMeas r) hVcomp,
      Measure.map_smul,
      Measure.map_map (hPathRewardMeas r) hZcomp] at hbase
    have hleftMapFunction : (pathReward r ∘ G ∘ Vmesh s) =
        (fun w => pathReward r (G (Vmesh s w))) := by
      funext w
      rfl
    have hrightMapFunction : (pathReward r ∘ G ∘ Zmesh s) =
        (fun w => pathReward r (G (Zmesh s w))) := by
      funext w
      rfl
    rw [hleftMapFunction, hrightMapFunction] at hbase
    exact hbase
  have hPathRewardEq (r : NNReal) (z : rewardPath) (u : NNReal)
      (hu : rationalPathInverse r z = (u : WithTop NNReal))
      (hLc : ∀ t, ContinuousWithinAt (pathL z) (Ici t) t)
      (hAc : ∀ t, ContinuousWithinAt (pathA z) (Ici t) t) :
      pathReward r z = (pathL z u, pathA z u) := by
    have hL := hEvalRight (pathL z) hLc u
    have hA := hEvalRight (pathA z) hAc u
    dsimp only [pathReward]
    rw [hu]
    simp only [WithTop.coe_ne_top, if_false]
    rw [WithTop.untopD_coe (0 : NNReal) u]
    exact Prod.ext hL hA
  have hRationalPathInverse_eq (r : NNReal) (z : rewardPath)
      (hzero : pathClock z 0 = 0)
      (hmono : Monotone (fun t => pathClock z t))
      (hcont : Continuous (fun t => pathClock z t)) :
      rationalPathInverse r z =
        inverseLocalTime (fun t (_ : Unit) => pathClock z t) r () := by
    let f : NNReal → Unit → NNReal := fun t _ => pathClock z t
    by_cases htop : inverseLocalTime f r () = ⊤
    · have hnone (q : ℚ) : ¬ r < pathClock z (Real.toNNReal q) := by
        intro hq
        have hbound : inverseLocalTime f r () ≤ (Real.toNNReal q : WithTop NNReal) := by
          dsimp [inverseLocalTime, f]
          exact sInf_le ⟨Real.toNNReal q, hq, rfl⟩
        rw [htop] at hbound
        exact (not_le_of_gt (WithTop.coe_lt_top _)) hbound
      simp [rationalPathInverse, f, hnone, htop]
    · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp htop
      have hset : {t : NNReal | r < pathClock z t} = Set.Ioi u := by
        simpa [f] using
          (Kyprianou.Ch06.WorkerC.continuousClockInverseInterval
            f () hmono hcont hzero r u hu.symm)
      have hlower : (u : WithTop NNReal) ≤ rationalPathInverse r z := by
        apply le_iInf
        intro q
        by_cases hq : r < pathClock z (Real.toNNReal q)
        · have hqu : u < Real.toNNReal q := by
            have hmem : Real.toNNReal q ∈ {t : NNReal | r < pathClock z t} := hq
            rw [hset] at hmem
            exact hmem
          simpa only [if_pos hq] using
            (WithTop.coe_le_coe.mpr hqu.le : (u : WithTop NNReal) ≤ _)
        · change (u : WithTop NNReal) ≤
            (if r < pathClock z (Real.toNNReal q) then
              (Real.toNNReal q : WithTop NNReal) else ⊤)
          rw [if_neg hq]
          exact le_top
      have hupper : rationalPathInverse r z ≤ (u : WithTop NNReal) := by
        apply le_of_forall_gt
        intro y hy
        by_cases hyTop : y = ⊤
        · subst y
          let v : NNReal := u + 1
          have huv : u < v := by
            dsimp [v]
            exact lt_add_of_pos_right _ zero_lt_one
          have huvR : (u : Real) < (v : Real) := by exact_mod_cast huv
          obtain ⟨q, hqu, _⟩ := exists_rat_btwn huvR
          have hq0 : 0 ≤ (q : Real) := le_trans (NNReal.coe_nonneg u) hqu.le
          have hqNN : u < Real.toNNReal q := by
            have hqco : (u : Real) < (Real.toNNReal q : Real) := by
              simpa [Real.coe_toNNReal q hq0] using hqu
            exact_mod_cast hqco
          have hcross : r < pathClock z (Real.toNNReal q) := by
            have hmem : Real.toNNReal q ∈ Set.Ioi u := hqNN
            rw [← hset] at hmem
            exact hmem
          have hRle : rationalPathInverse r z ≤ (Real.toNNReal q : WithTop NNReal) := by
            dsimp [rationalPathInverse]
            calc
              (⨅ q' : ℚ, if r < pathClock z (Real.toNNReal q') then
                  (Real.toNNReal q' : WithTop NNReal) else ⊤)
                  ≤ (if r < pathClock z (Real.toNNReal q) then
                    (Real.toNNReal q : WithTop NNReal) else ⊤) := iInf_le _ q
              _ = _ := if_pos hcross
          exact lt_of_le_of_lt hRle (WithTop.coe_lt_top _)
        · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hyTop
          rw [← hv] at hy ⊢
          have huv : u < v := WithTop.coe_lt_coe.mp hy
          have huvR : (u : Real) < (v : Real) := by exact_mod_cast huv
          obtain ⟨q, hqu, hqv⟩ := exists_rat_btwn huvR
          have hq0 : 0 ≤ (q : Real) := le_trans (NNReal.coe_nonneg u) hqu.le
          have hqNN : u < Real.toNNReal q := by
            have hqco : (u : Real) < (Real.toNNReal q : Real) := by
              simpa [Real.coe_toNNReal q hq0] using hqu
            exact_mod_cast hqco
          have hqNNv : Real.toNNReal q < v := by
            have hqco : (Real.toNNReal q : Real) < (v : Real) := by
              simpa [Real.coe_toNNReal q hq0] using hqv
            exact_mod_cast hqco
          have hcross : r < pathClock z (Real.toNNReal q) := by
            have hmem : Real.toNNReal q ∈ Set.Ioi u := hqNN
            rw [← hset] at hmem
            exact hmem
          have hRle : rationalPathInverse r z ≤ (Real.toNNReal q : WithTop NNReal) := by
            dsimp [rationalPathInverse]
            calc
              (⨅ q' : ℚ, if r < pathClock z (Real.toNNReal q') then
                  (Real.toNNReal q' : WithTop NNReal) else ⊤)
                  ≤ (if r < pathClock z (Real.toNNReal q) then
                    (Real.toNNReal q : WithTop NNReal) else ⊤) := iInf_le _ q
              _ = _ := if_pos hcross
          exact lt_of_le_of_lt hRle (WithTop.coe_lt_coe.mpr hqNNv)
      rw [← hu]
      exact le_antisymm hupper hlower
  have hPathClockAtInverse (r : NNReal) (z : rewardPath) (u : NNReal)
      (hu : rationalPathInverse r z = (u : WithTop NNReal))
      (hzero : pathClock z 0 = 0)
      (hmono : Monotone (fun t => pathClock z t))
      (hcont : Continuous (fun t => pathClock z t)) :
      pathClock z u = r := by
    have hinv : inverseLocalTime (fun t (_ : Unit) => pathClock z t) r () =
        (u : WithTop NNReal) := by
      rw [← hRationalPathInverse_eq r z hzero hmono hcont]
      exact hu
    let f : NNReal → Unit → NNReal := fun t _ => pathClock z t
    have hset : {t : NNReal | r < pathClock z t} = Ioi u := by
      simpa [f] using
        (Kyprianou.Ch06.WorkerC.continuousClockInverseInterval
          f () hmono hcont hzero r u hinv)
    have hnot : ¬ r < pathClock z u := by
      intro h
      have hm : u ∈ {t : NNReal | r < pathClock z t} := h
      rw [hset] at hm
      exact (lt_irrefl u) hm
    have hle : pathClock z u ≤ r := le_of_not_gt hnot
    have hge : r ≤ pathClock z u := by
      by_contra hn
      have hlt : pathClock z u < r := lt_of_not_ge hn
      have hpow : Tendsto (fun n : Nat => (1 : NNReal) / 2 ^ n)
          atTop (𝓝 0) := by
        simp only [one_div, ← inv_pow]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have htime : Tendsto (fun n : Nat => u + 1 / 2 ^ n)
          atTop (𝓝[Ici u] u) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · simpa using tendsto_const_nhds.add hpow
        · exact Eventually.of_forall (fun n =>
            le_add_of_nonneg_right (show (0 : NNReal) ≤ (1 : NNReal) / 2 ^ n from by positivity))
      have hclock : Tendsto (fun n : Nat => pathClock z (u + 1 / 2 ^ n))
          atTop (𝓝 (pathClock z u)) :=
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp htime
      have hltEv : ∀ᶠ n : Nat in atTop, pathClock z (u + 1 / 2 ^ n) < r :=
        hclock.eventually (isOpen_Iio.mem_nhds hlt)
      have hgeEv : ∀ᶠ n : Nat in atTop, r ≤ pathClock z (u + 1 / 2 ^ n) := by
        have hcross (n : Nat) : r < pathClock z (u + 1 / 2 ^ n) := by
          have hu' : u < u + 1 / 2 ^ n := lt_add_of_pos_right _ (by positivity)
          have hm : u + 1 / 2 ^ n ∈ Ioi u := hu'
          rw [← hset] at hm
          exact hm
        exact Eventually.of_forall (fun n => (hcross n).le)
      have hfalse : ∀ᶠ n : Nat in atTop, False := by
        filter_upwards [hltEv, hgeEv] with n hlt' hge'
        exact (not_le_of_gt hlt') hge'
      obtain ⟨n, hn⟩ := hfalse.exists
      exact hn
    exact le_antisymm hle hge
  have hPathRewardSum (r : NNReal) (z : rewardPath) (u : NNReal)
      (hu : rationalPathInverse r z = (u : WithTop NNReal))
      (hLc : ∀ t, ContinuousWithinAt (pathL z) (Ici t) t)
      (hAc : ∀ t, ContinuousWithinAt (pathA z) (Ici t) t)
      (hzero : pathClock z 0 = 0)
      (hmono : Monotone (fun t => pathClock z t))
      (hcont : Continuous (fun t => pathClock z t)) :
      (pathReward r z).1 + (pathReward r z).2 = (r : Real) := by
    rw [hPathRewardEq r z u hu hLc hAc]
    have hvalue := hPathClockAtInverse r z u hu hzero hmono hcont
    have hvalueR : (pathClock z u : Real) = (r : Real) := by exact_mod_cast hvalue
    simpa [pathClock, pathL, pathA] using hvalueR
  have hPathRewardBounds (r : NNReal) (z : rewardPath)
      (hzero : pathClock z 0 = 0)
      (hmono : Monotone (fun t => pathClock z t))
      (hcont : Continuous (fun t => pathClock z t))
      (hL0 : pathL z 0 = 0) (hA0 : pathA z 0 = 0)
      (hLmono : Monotone (pathL z)) (hAmono : Monotone (pathA z))
      (hLc : ∀ t, ContinuousWithinAt (pathL z) (Ici t) t)
      (hAc : ∀ t, ContinuousWithinAt (pathA z) (Ici t) t) :
      (0 ≤ (pathReward r z).1 ∧ (pathReward r z).1 ≤ (r : Real)) ∧
      (0 ≤ (pathReward r z).2 ∧ (pathReward r z).2 ≤ (r : Real)) := by
    by_cases htop : rationalPathInverse r z = ⊤
    · have hInvTop : inverseLocalTime (fun t (_ : Unit) => pathClock z t) r () = ⊤ := by
        rw [← hRationalPathInverse_eq r z hzero hmono hcont]
        exact htop
      have hclockle (t : NNReal) : pathClock z t ≤ r := by
        by_contra hnot
        have hcross : r < pathClock z t := lt_of_not_ge hnot
        have hInvle : inverseLocalTime (fun u (_ : Unit) => pathClock z u) r () ≤
            (t : WithTop NNReal) := by
          dsimp [inverseLocalTime]
          exact sInf_le ⟨t, hcross, rfl⟩
        rw [hInvTop] at hInvle
        exact (not_le_of_gt (WithTop.coe_lt_top t)) hInvle
      have htermL : pathTerminalL z ≤ (r : ENNReal) := by
        apply iSup_le
        intro n
        apply ENNReal.coe_le_coe.mpr
        have hpart : (z n).2.2.1 ≤ pathClock z n := by
          dsimp [pathClock]
          exact le_add_of_nonneg_right (zero_le)
        exact hpart.trans (hclockle n)
      have htermA : pathTerminalA z ≤ (r : ENNReal) := by
        apply iSup_le
        intro n
        apply ENNReal.coe_le_coe.mpr
        have hpart : (z n).2.2.2 ≤ pathClock z n := by
          dsimp [pathClock]
          exact le_add_of_nonneg_left (zero_le)
        exact hpart.trans (hclockle n)
      have htermLreal : (pathTerminalL z).toReal ≤ (r : Real) := by
        have hfin : pathTerminalL z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top htermL
        have hle := (ENNReal.toReal_le_toReal hfin ENNReal.coe_ne_top).2 htermL
        simpa using hle
      have htermAreal : (pathTerminalA z).toReal ≤ (r : Real) := by
        have hfin : pathTerminalA z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top htermA
        have hle := (ENNReal.toReal_le_toReal hfin ENNReal.coe_ne_top).2 htermA
        simpa using hle
      simp only [pathReward, htop]
      constructor
      · constructor
        · exact ENNReal.toReal_nonneg
        · exact htermLreal
      · constructor
        · exact ENNReal.toReal_nonneg
        · exact htermAreal
    · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp htop
      have hsum := hPathRewardSum r z u hu.symm hLc hAc hzero hmono hcont
      rw [hPathRewardEq r z u hu.symm hLc hAc] at hsum
      have hLnon : 0 ≤ pathL z u := by
        rw [← hL0]
        exact hLmono (zero_le)
      have hAnon : 0 ≤ pathA z u := by
        rw [← hA0]
        exact hAmono (zero_le)
      constructor
      · constructor
        · rw [hPathRewardEq r z u hu.symm hLc hAc]
          exact hLnon
        · rw [hPathRewardEq r z u hu.symm hLc hAc]
          linarith
      · constructor
        · rw [hPathRewardEq r z u hu.symm hLc hAc]
          exact hAnon
        · rw [hPathRewardEq r z u hu.symm hLc hAc]
          linarith
  obtain ⟨contactSet, hContactSet, hContactPath⟩ :=
    Kyprianou.Ch06.WorkerC.maximumContactJointVersion P X hX
  have hGshiftedAt (T : Omega → WithTop NNReal)
      (hTcontact : ∀ᵐ w ∂P, T w ≠ ⊤ →
        X ((T w).untopD 0) w = runningMaximum X ((T w).untopD 0) w) :
      ∀ᵐ w ∂P, ∀ hfinite : T w ≠ ⊤,
      G (ShiftedLocalTimeTriple X L T w) =
        (fun t =>
          (X ((T w).untopD 0 + t) w - X ((T w).untopD 0) w,
            drawdown X ((T w).untopD 0 + t) w,
            (L ((T w).untopD 0 + t) w - L ((T w).untopD 0) w,
              A ((T w).untopD 0 + t) w - A ((T w).untopD 0) w))) := by
    filter_upwards [hTcontact, hCad, hAocc, hContactPath]
      with w hstart hx hocc hcontactPath
    intro hfinite
    let s := (T w).untopD 0
    let Y : NNReal → Omega → Real := fun u v => X (s+u) v-X s v
    have hb (r : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 r) := by
      obtain ⟨b, hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X u w) (fun t => (hx t).1) (fun t => (hx t).2) r
      refine ⟨b, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact hb ⟨⟨u, hu⟩, rfl⟩
    have hCm : MeasurableSet (MaximumContactTimes X w) := by
      have he : MaximumContactTimes X w =
          (fun u : NNReal => (u, w)) ⁻¹' contactSet := by
        ext u
        exact (hcontactPath u).symm
      rw [he]
      exact hContactSet.preimage (measurable_id.prodMk measurable_const)
    have hR (t : NNReal) : ContinuousWithinAt (fun u => X u w) (Ici t) t :=
      (hx t).1
    have hLeft (t : NNReal) (ht : 0 < t) : ∃ y : Real,
        Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (𝓝 y) := (hx t).2
    have hShift := Bridges.shiftedStoppedCadlagV2 (fun u => X u w) s (X s w) 0 ⊤ hR hLeft
    simp only [ne_eq, not_true_eq_false, false_and, if_false] at hShift
    have hYC : ProbabilityTheory.IsCadlag (fun u => Y u w) := by
      intro t
      refine ⟨hShift.1 t, ?_⟩
      by_cases ht0 : t = 0
      · subst t
        refine ⟨0, ?_⟩
        have hleft : nhdsWithin (0 : NNReal) (Iio 0) = ⊥ := by
          rw [show Iio (0 : NNReal) = ∅ from Iio_eq_empty_iff.mpr isMin_bot,
            nhdsWithin_empty]
        rw [hleft]
        exact tendsto_bot
      · exact hShift.2 t (pos_iff_ne_zero.mpr ht0)
    have hRaw : raw (ShiftedLocalTimeTriple X L T w) = fun u => Y u w := by
      funext u
      simp [raw, ShiftedLocalTimeTriple, hfinite, Y, s]
    funext t
    have hInc := Kyprianou.Ch06.WorkerC3.occupationIncrementAtContact X w
      (fun u => A u w) s t (hstart hfinite) hb hCm (hApath w).2.1 hocc
    have hE : H t (raw (ShiftedLocalTimeTriple X L T w)) =
        ((A (s+t) w - A s w : NNReal) : ENNReal) := by
      rw [hRaw, hHE t _ hYC]
      exact hInc.symm
    simp only [G]
    rw [hE]
    simp [ShiftedLocalTimeTriple, hfinite, s]
  have hTcontact (s : NNReal) : ∀ᵐ w ∂P, Tmesh s w ≠ ⊤ →
      X ((Tmesh s w).untopD 0) w =
        runningMaximum X ((Tmesh s w).untopD 0) w := by
    rcases hMeshSpec s with ⟨_, hTmeshEq, _, _, _, _, _⟩
    obtain ⟨T', _, hT'eq, hT'bad⟩ :=
      Kyprianou.Ch06.WorkerC3.commonClockInverseStoppedContactVersionWithoutCompleteness
        P F X L A hX hL.1 hL hA s
    have hT'contact : ∀ᵐ w ∂P, T' w ≠ ⊤ →
        X ((T' w).untopD 0) w = runningMaximum X ((T' w).untopD 0) w := by
      rw [ae_iff]
      simpa [_root_.not_imp] using hT'bad
    have hTeq : ∀ᵐ w ∂P, Tmesh s w = T' w := by
      filter_upwards [hTmeshEq, hT'eq] with w hw hT'
      exact hw.trans hT'.symm
    filter_upwards [hTeq, hT'contact] with w hw hcontact hfinite
    have hfinite' : T' w ≠ ⊤ := by simpa [hw] using hfinite
    simpa [hw] using hcontact hfinite'
  have hGmeshAt (s : NNReal) : ∀ᵐ w ∂P, Tmesh s w ≠ ⊤ →
      G (Vmesh s w) = (fun t =>
        (X ((Tmesh s w).untopD 0 + t) w - X ((Tmesh s w).untopD 0) w,
          drawdown X ((Tmesh s w).untopD 0 + t) w,
          (L ((Tmesh s w).untopD 0 + t) w - L ((Tmesh s w).untopD 0) w,
            A ((Tmesh s w).untopD 0 + t) w - A ((Tmesh s w).untopD 0) w))) := by
    rcases hMeshSpec s with ⟨_, _, _, _, hVeq, _, _⟩
    have hGshift := hGshiftedAt (Tmesh s) (hTcontact s)
    filter_upwards [hVeq, hGshift] with w hv hgs hfinite
    have hv' := hv hfinite
    dsimp only [Vmesh] at ⊢
    rw [hv']
    exact hgs hfinite
  let endpointDifference (W : NNReal → Omega → NNReal) (s u : NNReal) (w : Omega) : ℝ :=
    (InverseMesh74de.stoppedClock W (Tmesh u) w).toReal -
    (InverseMesh74de.stoppedClock W (Tmesh s) w).toReal
  have hMeshInverse (s : NNReal) : ∀ᵐ w ∂P, Tmesh s w = inverseLocalTime C s w :=
    (hMeshSpec s).2.1
  have hJointIncrements (s d : NNReal) : ∀ᵐ w ∂P,
      (endpointDifference L s (s+d) w, endpointDifference A s (s+d) w) =
        if Tmesh s w = ⊤ then (0, 0) else pathReward d (G (Vmesh s w)) := by
    filter_upwards [hL.2.2.1, hGmeshAt s, hMeshInverse s, hMeshInverse (s+d)] with
      w hLw hZ hS hT
    let c (v : NNReal) := C v w
    have hcm : Monotone c := hLw.2.1.add (hApath w).2.1
    have hcc : Continuous c := hLw.1.add (hApath w).2.2
    have hcz : c 0 = 0 := by simp [c, C, hLw.2.2.1, (hApath w).1]
    have his : inverseLocalTime (fun u (_ : Unit) => c u) s () = Tmesh s w := hS.symm
    have hit : inverseLocalTime (fun u (_ : Unit) => c u) (s+d) () = Tmesh (s+d) w := hT.symm
    by_cases htop : Tmesh s w = ⊤
    · have ho : Tmesh s w ≤ Tmesh (s+d) w := by
        calc
          Tmesh s w = inverseLocalTime (fun u (_ : Unit) => c u) s () := hS
          _ ≤ inverseLocalTime (fun u (_ : Unit) => c u) (s+d) () :=
            InverseMesh74de.inverse_mono c (show s ≤ s+d from le_add_of_nonneg_right zero_le)
          _ = Tmesh (s+d) w := hT.symm
      have htn : Tmesh (s+d) w = ⊤ := by
        rw [htop] at ho
        exact top_unique ho
      have hdead (W : NNReal → Omega → NNReal) (hm : Monotone (fun u => W u w)) :
          endpointDifference W s (s+d) w = 0 := by
        change (InverseMesh74de.stoppedClock W (Tmesh (s+d)) w).toReal -
          (InverseMesh74de.stoppedClock W (Tmesh s) w).toReal = 0
        rw [InverseMesh74de.stoppedClock_terminal W _ w htn hm,
          InverseMesh74de.stoppedClock_terminal W _ w htop hm, sub_self]
      rw [if_pos htop, hdead L hLw.2.1, hdead A (hApath w).2.1]
    · rw [if_neg htop]
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htop
      let z := G (Vmesh s w)
      have hz : z = fun v => (X (t+v) w-X t w, drawdown X (t+v) w,
          (L (t+v) w-L t w, A (t+v) w-A t w)) := by
        simpa only [z, ← ht, WithTop.untopD_coe] using hZ htop
      have hd (v : NNReal) : pathClock z v = c (t+v) - c t := by
        have htime : t ≤ t+v := le_add_of_nonneg_right zero_le
        have hl := hLw.2.1 htime
        have ha := (hApath w).2.1 htime
        change (z v).2.2.1 + (z v).2.2.2 = (L (t+v) w + A (t+v) w) - (L t w + A t w)
        rw [hz]
        apply NNReal.eq
        simp only [NNReal.coe_add, NNReal.coe_sub hl, NNReal.coe_sub ha,
          NNReal.coe_sub (add_le_add hl ha)]
        ring
      have hd0 : pathClock z 0 = 0 := by rw [hd]; simp
      have hdm : Monotone (fun v => pathClock z v) := by
        intro a b hab
        calc
          pathClock z a = c (t+a) - c t := hd a
          _ ≤ c (t+b) - c t := by
            have htime : t+a ≤ t+b := by
              simpa [add_comm] using add_le_add_left hab t
            exact tsub_le_tsub_right (hcm htime) (c t)
          _ = pathClock z b := (hd b).symm
      have hdc : Continuous (fun v => pathClock z v) := by
        rw [funext hd]
        exact (hcc.comp (continuous_const.add continuous_id)).sub continuous_const
      let shifted (v : NNReal) (_ : Unit) := c (t+v) - c t
      have hI : rationalPathInverse d z = inverseLocalTime shifted d () := by
        rw [hRationalPathInverse_eq d z hd0 hdm hdc]
        have he : (fun v (_ : Unit) => pathClock z v) = shifted := by
          funext v a
          exact hd v
        rw [he]
      have heL : pathL z = fun v => ((L (t+v) w-L t w : NNReal) : ℝ) := by rw [hz]
      have heA : pathA z = fun v => ((A (t+v) w-A t w : NNReal) : ℝ) := by rw [hz]
      have hcL : Continuous (pathL z) := by
        rw [heL]
        exact NNReal.continuous_coe.comp ((hLw.1.comp (continuous_const.add continuous_id)).sub
          continuous_const)
      have hcA : Continuous (pathA z) := by
        rw [heA]
        exact NNReal.continuous_coe.comp (((hApath w).2.2.comp (continuous_const.add continuous_id)).sub
          continuous_const)
      have hfinite (u : NNReal) (hu : inverseLocalTime shifted d () = (u : WithTop NNReal)) :=
        hPathRewardEq d z u (hI.trans hu) (fun _ => hcL.continuousWithinAt)
          (fun _ => hcA.continuousWithinAt)
      have hterminal (hu : inverseLocalTime shifted d () = ⊤) :
          pathReward d z =
            ((⨆ n : ℕ, ((L (t+n) w-L t w : NNReal) : ENNReal)).toReal,
             (⨆ n : ℕ, ((A (t+n) w-A t w : NNReal) : ENNReal)).toReal) := by
        have htop' : rationalPathInverse d z = ⊤ := hI.trans hu
        change (if rationalPathInverse d z = ⊤ then
          ((pathTerminalL z).toReal, (pathTerminalA z).toReal) else _) = _
        rw [if_pos htop']
        apply Prod.ext
        · simp [pathTerminalL, hz]
        · simp [pathTerminalA, hz]
      apply Prod.ext
      · apply InverseMesh74de.endpoint_increment L (Tmesh s) (Tmesh (s+d)) w
          hLw.2.1 hLw.1 hLw.2.2.1 c (fun u => le_add_of_nonneg_right zero_le)
          hcm hcc hcz s d t ht.symm his hit (pathReward d z).1
        · intro u hu
          rw [hfinite u hu]
          exact congrFun heL u
        · intro hu
          exact congrArg Prod.fst (hterminal hu)
      · apply InverseMesh74de.endpoint_increment A (Tmesh s) (Tmesh (s+d)) w
          (hApath w).2.1 (hApath w).2.2 (hApath w).1 c (fun u => le_add_of_nonneg_left zero_le)
          hcm hcc hcz s d t ht.symm his hit (pathReward d z).2
        · intro u hu
          rw [hfinite u hu]
          exact congrFun heA u
        · intro hu
          exact congrArg Prod.snd (hterminal hu)

  have hStopFiltration : IsFiltration stopFiltration := by
    constructor
    · intro s t hst H hH
      rw [MeasurableSpace.measurableSet_iInf] at hH ⊢
      intro u
      exact hH ⟨u, hst.trans_lt u.2⟩
    · intro t H hH
      have hInf := (MeasurableSpace.measurableSet_iInf.mp hH)
      exact hL.1.2 (t+1) H (hInf ⟨t+1, lt_add_one t⟩)
  have hStopRightContinuous : IsRightContinuousFiltration stopFiltration := by
    intro t
    ext H
    simp only [stopFiltration, MeasurableSpace.measurableSet_iInf]
    constructor
    · intro hH v u
      exact hH ⟨u, lt_trans v.2 u.2⟩
    · intro hH u
      obtain ⟨v, htv, hvu⟩ := exists_between u.2
      exact hH ⟨v, htv⟩ ⟨u, hvu⟩

  have hShiftBounds (w : Omega) (t : NNReal) (z : rewardPath)
      (hz : ∀ v, (z v).2.2 =
        (L (t+v) w - L t w, A (t+v) w - A t w))
      (hLw : Continuous (fun u => L u w) ∧ Monotone (fun u => L u w) ∧ L 0 w = 0)
      (hAw : Continuous (fun u => A u w) ∧ Monotone (fun u => A u w) ∧ A 0 w = 0)
      (d : NNReal) :
      (0 ≤ (pathReward d z).1 ∧ (pathReward d z).1 ≤ (d : Real)) ∧
      (0 ≤ (pathReward d z).2 ∧ (pathReward d z).2 ≤ (d : Real)) := by
    let c (u : NNReal) := L u w + A u w
    have hcm : Monotone c := hLw.2.1.add hAw.2.1
    have hcc : Continuous c := hLw.1.add hAw.1
    have hcz : c 0 = 0 := by simp [c, hLw.2.2, hAw.2.2]
    have hclock (v : NNReal) : pathClock z v = c (t+v) - c t := by
      change (z v).2.2.1 + (z v).2.2.2 = (L (t+v) w + A (t+v) w) - (L t w + A t w)
      rw [hz v]
      apply NNReal.eq
      simp only [NNReal.coe_add, NNReal.coe_sub
        (hLw.2.1 (le_add_of_nonneg_right zero_le)),
        NNReal.coe_sub (hAw.2.1 (le_add_of_nonneg_right zero_le)),
        NNReal.coe_sub (add_le_add
          (hLw.2.1 (le_add_of_nonneg_right zero_le))
          (hAw.2.1 (le_add_of_nonneg_right zero_le)))]
      ring
    have hzero : pathClock z 0 = 0 := by rw [hclock]; simp
    have hmono : Monotone (fun v => pathClock z v) := by
      intro a b hab
      change pathClock z a ≤ pathClock z b
      rw [hclock a, hclock b]
      have htime : t+a ≤ t+b := by simpa [add_comm] using add_le_add_left hab t
      exact tsub_le_tsub_right (hcm htime) (c t)
    have hcont : Continuous (fun v => pathClock z v) := by
      rw [funext hclock]
      exact (hcc.comp (continuous_const.add continuous_id)).sub continuous_const
    have heL : pathL z = fun v => ((L (t+v) w - L t w : NNReal) : Real) := by
      funext v
      change ((z v).2.2.1 : Real) = _
      rw [hz v]
    have heA : pathA z = fun v => ((A (t+v) w - A t w : NNReal) : Real) := by
      funext v
      change ((z v).2.2.2 : Real) = _
      rw [hz v]
    have hL0 : pathL z 0 = 0 := by rw [heL]; simp
    have hA0 : pathA z 0 = 0 := by rw [heA]; simp
    have hLmono : Monotone (pathL z) := by
      rw [heL]
      intro a b hab
      change ((L (t+a) w - L t w : NNReal) : Real) ≤ _
      have htime : t+a ≤ t+b := by simpa [add_comm] using add_le_add_left hab t
      exact_mod_cast (tsub_le_tsub_right (hLw.2.1 htime) (L t w))
    have hAmono : Monotone (pathA z) := by
      rw [heA]
      intro a b hab
      change ((A (t+a) w - A t w : NNReal) : Real) ≤ _
      have htime : t+a ≤ t+b := by simpa [add_comm] using add_le_add_left hab t
      exact_mod_cast (tsub_le_tsub_right (hAw.2.1 htime) (A t w))
    have hLc : Continuous (pathL z) := by
      rw [heL]
      exact NNReal.continuous_coe.comp
        ((hLw.1.comp (continuous_const.add continuous_id)).sub continuous_const)
    have hAc : Continuous (pathA z) := by
      rw [heA]
      exact NNReal.continuous_coe.comp
        ((hAw.1.comp (continuous_const.add continuous_id)).sub continuous_const)
    exact hPathRewardBounds d z hzero hmono hcont hL0 hA0 hLmono hAmono
      (fun _ => hLc.continuousWithinAt) (fun _ => hAc.continuousWithinAt)

  have hOriginalBounds (d : NNReal) : ∀ᵐ w ∂P,
      (0 ≤ (pathReward d (G (OriginalLocalTimeTriple X L w))).1 ∧
        (pathReward d (G (OriginalLocalTimeTriple X L w))).1 ≤ (d : Real)) ∧
      (0 ≤ (pathReward d (G (OriginalLocalTimeTriple X L w))).2 ∧
        (pathReward d (G (OriginalLocalTimeTriple X L w))).2 ≤ (d : Real)) := by
    filter_upwards [hL.2.2.1, hGoriginal] with w hLw hGo
    have hAw : Continuous (fun u => A u w) ∧ Monotone (fun u => A u w) ∧ A 0 w = 0 :=
      ⟨(hApath w).2.2, (hApath w).2.1, (hApath w).1⟩
    have hz (v : NNReal) :
        (G (OriginalLocalTimeTriple X L w) v).2.2 =
          (L (0+v) w - L 0 w, A (0+v) w - A 0 w) := by
      rw [hGo]
      simp [hAw.2.2]
    exact hShiftBounds w 0 (G (OriginalLocalTimeTriple X L w)) hz
      ⟨hLw.1, hLw.2.1, hLw.2.2.1⟩ hAw d

  let meshNN (n : Nat) : NNReal := (1 / 2 : NNReal)^n
  let meshReal (n : Nat) : Real := (meshNN n : Real)
  let meshLevel (n i : Nat) : NNReal := (i : NNReal) * meshNN n
  have meshLevel_succ (n i : Nat) : meshLevel n (i+1) = meshLevel n i + meshNN n := by
    simp [meshLevel, Nat.cast_succ, add_mul]
  let meshT (n : Nat) : Nat → Omega → WithTop NNReal := fun i => Tmesh (meshLevel n i)
  have hMeshStop (n i : Nat) : IsStopTime stopFiltration (meshT n i) := by
    exact (hMeshSpec (meshLevel n i)).1
  have hMeshOrder (n : Nat) : ∀ᵐ w ∂P, Monotone (meshT n · w) := by
    have hAll : ∀ᵐ w ∂P, ∀ i, meshT n i w = inverseLocalTime C (meshLevel n i) w := by
      apply ae_all_iff.mpr
      intro i
      simpa [meshT] using hMeshInverse (meshLevel n i)
    filter_upwards [hAll] with w hw
    intro i j hij
    change meshT n i w ≤ meshT n j w
    rw [hw i, hw j]
    apply InverseMesh74de.inverse_mono
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)
  have hShiftRewardBounds (s d : NNReal) : ∀ᵐ w ∂P, Tmesh s w ≠ ⊤ →
      (0 ≤ (pathReward d (G (Vmesh s w))).1 ∧
        (pathReward d (G (Vmesh s w))).1 ≤ (d : Real)) ∧
      (0 ≤ (pathReward d (G (Vmesh s w))).2 ∧
        (pathReward d (G (Vmesh s w))).2 ≤ (d : Real)) := by
    filter_upwards [hL.2.2.1, hGmeshAt s] with w hLw hGshift
    intro hfinite
    let z := G (Vmesh s w)
    let t := (Tmesh s w).untopD 0
    have hzfull : z = fun v =>
        (X (t+v) w-X t w, drawdown X (t+v) w,
          (L (t+v) w-L t w, A (t+v) w-A t w)) := by
      simpa [z, t] using hGshift hfinite
    have hz (v : NNReal) : (z v).2.2 =
        (L (t+v) w-L t w, A (t+v) w-A t w) := by
      have h := congrArg (fun f : rewardPath => (f v).2.2) hzfull
      exact h
    have hAw : Continuous (fun u => A u w) ∧ Monotone (fun u => A u w) ∧ A 0 w = 0 :=
      ⟨(hApath w).2.2, (hApath w).2.1, (hApath w).1⟩
    exact hShiftBounds w t z hz
      ⟨hLw.1, hLw.2.1, hLw.2.2.1⟩ hAw d

  let rowCut (n : Nat) : Nat := (n+1) * 2^n
  let rowFiltration (n : Nat) : Filtration Nat _ :=
    InverseMesh74de.rowFiltration stopFiltration (meshT n) (hMeshStop n) (rowCut n)
  let aliveWeight (n i : Nat) (w : Omega) : Real :=
    if i < rowCut n then
      if InverseMesh74de.suffixStop (meshT n) (rowCut n) i w = ⊤ then 0 else 1
    else 0
  let rewardL (n i : Nat) (w : Omega) : Real :=
    if i < rowCut n then
      (InverseMesh74de.stoppedClock L
        (InverseMesh74de.suffixStop (meshT n) (rowCut n) (i+1)) w).toReal -
      (InverseMesh74de.stoppedClock L
        (InverseMesh74de.suffixStop (meshT n) (rowCut n) i) w).toReal
    else 0
  let rewardA (n i : Nat) (w : Omega) : Real :=
    if i < rowCut n then
      (InverseMesh74de.stoppedClock A
        (InverseMesh74de.suffixStop (meshT n) (rowCut n) (i+1)) w).toReal -
      (InverseMesh74de.stoppedClock A
        (InverseMesh74de.suffixStop (meshT n) (rowCut n) i) w).toReal
    else 0
  let rateL (n : Nat) : Real :=
    ∫ w, (pathReward (meshNN n) (G (Zmesh 0 w))).1 ∂P
  let rateA (n : Nat) : Real :=
    ∫ w, (pathReward (meshNN n) (G (Zmesh 0 w))).2 ∂P

  have hEndpointL (n i : Nat) (hi : i < rowCut n) :
      (fun w => if i < rowCut n then
        (if InverseMesh74de.suffixStop (meshT n) (rowCut n) i w = ⊤ then 0 else
          (pathReward (meshNN n) (G (Vmesh (meshLevel n i) w))).1)
        else 0) =ᵐ[P] fun w => rewardL n i w := by
    filter_upwards [hMeshOrder n,
      InverseMesh74de.suffixStop_ae P (meshT n) (hMeshOrder n) (rowCut n) i hi.le,
      InverseMesh74de.suffixStop_ae P (meshT n) (hMeshOrder n) (rowCut n) (i+1) (by omega),
      hJointIncrements (meshLevel n i) (meshNN n)] with w horder hi0 hi1 hj
    have hpair := by simpa [meshT, meshLevel_succ] using hj
    have hfirst := congrArg Prod.fst hpair
    change (if i < rowCut n then
      (if InverseMesh74de.suffixStop (meshT n) (rowCut n) i w = ⊤ then 0 else
        (pathReward (meshNN n) (G (Vmesh (meshLevel n i) w))).1)
      else 0) = if i < rowCut n then
        (InverseMesh74de.stoppedClock L
          (InverseMesh74de.suffixStop (meshT n) (rowCut n) (i+1)) w).toReal -
        (InverseMesh74de.stoppedClock L
          (InverseMesh74de.suffixStop (meshT n) (rowCut n) i) w).toReal
      else 0
    simp only [if_pos hi]
    have hsc1 : InverseMesh74de.stoppedClock L
        (InverseMesh74de.suffixStop (meshT n) (rowCut n) (i+1)) w =
          InverseMesh74de.stoppedClock L (meshT n (i+1)) w := by
      unfold InverseMesh74de.stoppedClock
      rw [hi1]
    have hsc0 : InverseMesh74de.stoppedClock L
        (InverseMesh74de.suffixStop (meshT n) (rowCut n) i) w =
          InverseMesh74de.stoppedClock L (meshT n i) w := by
      unfold InverseMesh74de.stoppedClock
      rw [hi0]
    rw [hi0, hsc1, hsc0]
    have hproj : (if Tmesh (meshLevel n i) w = ⊤ then
        (0, 0) else pathReward (meshNN n) (G (Vmesh (meshLevel n i) w))).1 =
        (if Tmesh (meshLevel n i) w = ⊤ then 0 else
          (pathReward (meshNN n) (G (Vmesh (meshLevel n i) w))).1) := by
      split_ifs <;> rfl
    rw [← hproj]
    simpa [endpointDifference, meshT, meshLevel_succ] using hfirst.symm
  have hEndpointA (n i : Nat) (hi : i < rowCut n) :
      (fun w => if i < rowCut n then
        (if InverseMesh74de.suffixStop (meshT n) (rowCut n) i w = ⊤ then 0 else
          (pathReward (meshNN n) (G (Vmesh (meshLevel n i) w))).2)
        else 0) =ᵐ[P] fun w => rewardA n i w := by
    filter_upwards [hMeshOrder n,
      InverseMesh74de.suffixStop_ae P (meshT n) (hMeshOrder n) (rowCut n) i hi.le,
      InverseMesh74de.suffixStop_ae P (meshT n) (hMeshOrder n) (rowCut n) (i+1) (by omega),
      hJointIncrements (meshLevel n i) (meshNN n)] with w horder hi0 hi1 hj
    have hpair := by simpa [meshT, meshLevel_succ] using hj
    have hsecond := congrArg Prod.snd hpair
    change (if i < rowCut n then
      (if InverseMesh74de.suffixStop (meshT n) (rowCut n) i w = ⊤ then 0 else
        (pathReward (meshNN n) (G (Vmesh (meshLevel n i) w))).2)
      else 0) = if i < rowCut n then
        (InverseMesh74de.stoppedClock A
          (InverseMesh74de.suffixStop (meshT n) (rowCut n) (i+1)) w).toReal -
        (InverseMesh74de.stoppedClock A
          (InverseMesh74de.suffixStop (meshT n) (rowCut n) i) w).toReal
      else 0
    simp only [if_pos hi]
    have hsc1 : InverseMesh74de.stoppedClock A
        (InverseMesh74de.suffixStop (meshT n) (rowCut n) (i+1)) w =
          InverseMesh74de.stoppedClock A (meshT n (i+1)) w := by
      unfold InverseMesh74de.stoppedClock
      rw [hi1]
    have hsc0 : InverseMesh74de.stoppedClock A
        (InverseMesh74de.suffixStop (meshT n) (rowCut n) i) w =
          InverseMesh74de.stoppedClock A (meshT n i) w := by
      unfold InverseMesh74de.stoppedClock
      rw [hi0]
    rw [hi0, hsc1, hsc0]
    have hproj : (if Tmesh (meshLevel n i) w = ⊤ then
        (0, 0) else pathReward (meshNN n) (G (Vmesh (meshLevel n i) w))).2 =
        (if Tmesh (meshLevel n i) w = ⊤ then 0 else
          (pathReward (meshNN n) (G (Vmesh (meshLevel n i) w))).2) := by
      split_ifs <;> rfl
    rw [← hproj]
    simpa [endpointDifference, meshT, meshLevel_succ] using hsecond.symm

  have hFleStop (t : NNReal) : F t ≤ stopFiltration t := by
    intro S hS
    rw [MeasurableSpace.measurableSet_iInf]
    intro u
    exact hL.1.1 u.2.le S hS
  have hLStopMeas (t : NNReal) : Measurable[stopFiltration t] (L t) :=
    (hL.2.1 t).mono (hFleStop t) le_rfl
  have hAStopMeas (t : NNReal) : Measurable[stopFiltration t] (A t) :=
    (hAadapt t).mono (hFleStop t) le_rfl

  rcases hMeshSpec 0 with ⟨_, _, _, hZ0meas, _, hZ0orig, _⟩
  have hRateBoundsL (n : Nat) : 0 ≤ rateL n ∧ rateL n ≤ meshReal n := by
    let f (w : Omega) := (pathReward (meshNN n) (G (Zmesh 0 w))).1
    have hfmeas : Measurable f := by
      dsimp [f]
      exact (hPathRewardMeas (meshNN n)).fst.comp (hG.comp hZ0meas)
    have hfbounds : ∀ᵐ w ∂P, 0 ≤ f w ∧ f w ≤ meshReal n := by
      filter_upwards [hOriginalBounds (meshNN n), hZ0orig] with w hb hz
      change 0 ≤ (pathReward (meshNN n) (G (Zmesh 0 w))).1 ∧
        (pathReward (meshNN n) (G (Zmesh 0 w))).1 ≤ meshReal n
      rw [← hz] at hb
      simpa [meshReal] using hb.1
    have hfnorm : ∀ᵐ w ∂P, ‖f w‖ ≤ meshReal n := by
      filter_upwards [hfbounds] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg hw.1]
      exact hw.2
    have hmem : MemLp f 2 P :=
      MeasureTheory.MemLp.of_bound hfmeas.aestronglyMeasurable (meshReal n) hfnorm
    have hint : Integrable f P := hmem.integrable (by norm_num)
    have hnonneg_ae : ∀ᵐ w ∂P, 0 ≤ f w := hfbounds.mono fun _ hw => hw.1
    have hupper_ae : ∀ᵐ w ∂P, f w ≤ meshReal n := hfbounds.mono fun _ hw => hw.2
    have hnonneg : 0 ≤ ∫ w, f w ∂P := integral_nonneg_of_ae hnonneg_ae
    have hle : ∫ w, f w ∂P ≤ meshReal n := by
      calc
        ∫ w, f w ∂P ≤ ∫ _w : Omega, meshReal n ∂P :=
          integral_mono_ae hint (integrable_const _) hupper_ae
        _ = meshReal n := by simp
    constructor
    · simpa [rateL, f] using hnonneg
    · simpa [rateL, f] using hle
  have hRateBoundsA (n : Nat) : 0 ≤ rateA n ∧ rateA n ≤ meshReal n := by
    let f (w : Omega) := (pathReward (meshNN n) (G (Zmesh 0 w))).2
    have hfmeas : Measurable f := by
      dsimp [f]
      exact (hPathRewardMeas (meshNN n)).snd.comp (hG.comp hZ0meas)
    have hfbounds : ∀ᵐ w ∂P, 0 ≤ f w ∧ f w ≤ meshReal n := by
      filter_upwards [hOriginalBounds (meshNN n), hZ0orig] with w hb hz
      change 0 ≤ (pathReward (meshNN n) (G (Zmesh 0 w))).2 ∧
        (pathReward (meshNN n) (G (Zmesh 0 w))).2 ≤ meshReal n
      rw [← hz] at hb
      simpa [meshReal] using hb.2
    have hfnorm : ∀ᵐ w ∂P, ‖f w‖ ≤ meshReal n := by
      filter_upwards [hfbounds] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg hw.1]
      exact hw.2
    have hmem : MemLp f 2 P :=
      MeasureTheory.MemLp.of_bound hfmeas.aestronglyMeasurable (meshReal n) hfnorm
    have hint : Integrable f P := hmem.integrable (by norm_num)
    have hnonneg_ae : ∀ᵐ w ∂P, 0 ≤ f w := hfbounds.mono fun _ hw => hw.1
    have hupper_ae : ∀ᵐ w ∂P, f w ≤ meshReal n := hfbounds.mono fun _ hw => hw.2
    have hnonneg : 0 ≤ ∫ w, f w ∂P := integral_nonneg_of_ae hnonneg_ae
    have hle : ∫ w, f w ∂P ≤ meshReal n := by
      calc
        ∫ w, f w ∂P ≤ ∫ _w : Omega, meshReal n ∂P :=
          integral_mono_ae hint (integrable_const _) hupper_ae
        _ = meshReal n := by simp
    constructor
    · simpa [rateA, f] using hnonneg
    · simpa [rateA, f] using hle

  have hRewardBoundsL (n i : Nat) : ∀ᵐ w ∂P,
      0 ≤ rewardL n i w ∧ rewardL n i w ≤ meshReal n := by
    by_cases hi : i < rowCut n
    · filter_upwards [hEndpointL n i hi,
        hShiftRewardBounds (meshLevel n i) (meshNN n),
        InverseMesh74de.suffixStop_ae P (meshT n) (hMeshOrder n) (rowCut n) i hi.le]
        with w he hb hs
      have hval : rewardL n i w =
          if InverseMesh74de.suffixStop (meshT n) (rowCut n) i w = ⊤ then 0 else
            (pathReward (meshNN n) (G (Vmesh (meshLevel n i) w))).1 := by
        simpa [hi] using he.symm
      rw [hval]
      by_cases htop : InverseMesh74de.suffixStop (meshT n) (rowCut n) i w = ⊤
      · simp [htop, meshReal]
      · have hfin : Tmesh (meshLevel n i) w ≠ ⊤ := by
          intro h
          exact htop (hs.trans h)
        simpa [htop, meshReal] using (hb hfin).1
    · filter_upwards [Eventually.of_forall (fun _ : Omega => trivial)] with w _
      simp [rewardL, hi]
      positivity
  have hRewardBoundsA (n i : Nat) : ∀ᵐ w ∂P,
      0 ≤ rewardA n i w ∧ rewardA n i w ≤ meshReal n := by
    by_cases hi : i < rowCut n
    · filter_upwards [hEndpointA n i hi,
        hShiftRewardBounds (meshLevel n i) (meshNN n),
        InverseMesh74de.suffixStop_ae P (meshT n) (hMeshOrder n) (rowCut n) i hi.le]
        with w he hb hs
      have hval : rewardA n i w =
          if InverseMesh74de.suffixStop (meshT n) (rowCut n) i w = ⊤ then 0 else
            (pathReward (meshNN n) (G (Vmesh (meshLevel n i) w))).2 := by
        simpa [hi] using he.symm
      rw [hval]
      by_cases htop : InverseMesh74de.suffixStop (meshT n) (rowCut n) i w = ⊤
      · simp [htop, meshReal]
      · have hfin : Tmesh (meshLevel n i) w ≠ ⊤ := by
          intro h
          exact htop (hs.trans h)
        simpa [htop, meshReal] using (hb hfin).2
    · filter_upwards [Eventually.of_forall (fun _ : Omega => trivial)] with w _
      simp [rewardA, hi]
      positivity

  have hObservedL (n i : Nat) :
      StronglyMeasurable[rowFiltration n (i+1)] (rewardL n i) := by
    by_cases hi : i < rowCut n
    · simpa [rewardL, hi, rowFiltration] using
        (InverseMesh74de.observed_difference stopFiltration hStopFiltration L hLStopMeas
          (meshT n) (hMeshStop n) (rowCut n) i)
    · simpa [rewardL, hi] using
        (stronglyMeasurable_const : StronglyMeasurable[rowFiltration n (i+1)]
          (fun _ : Omega => (0 : Real)))
  have hObservedA (n i : Nat) :
      StronglyMeasurable[rowFiltration n (i+1)] (rewardA n i) := by
    by_cases hi : i < rowCut n
    · simpa [rewardA, hi, rowFiltration] using
        (InverseMesh74de.observed_difference stopFiltration hStopFiltration A hAStopMeas
          (meshT n) (hMeshStop n) (rowCut n) i)
    · simpa [rewardA, hi] using
        (stronglyMeasurable_const : StronglyMeasurable[rowFiltration n (i+1)]
          (fun _ : Omega => (0 : Real)))

  have hAliveSet (n i : Nat) :
      MeasurableSet[rowFiltration n i]
        {w | InverseMesh74de.suffixStop (meshT n) (rowCut n) i w ≠ ⊤} := by
    change MeasurableSet[
      InformationAtStop stopFiltration
        (InverseMesh74de.suffixStop (meshT n) (rowCut n) i) ⊓
          (inferInstance : MeasurableSpace Omega)] _
    exact InverseMesh74de.alive_measurable stopFiltration hStopFiltration
      (InverseMesh74de.suffixStop (meshT n) (rowCut n) i)
      (InverseMesh74de.suffixStop_isStop stopFiltration (meshT n) (hMeshStop n)
        (rowCut n) i)
  have hWeightMeas (n i : Nat) :
      Measurable[rowFiltration n i] (aliveWeight n i) := by
    by_cases hi : i < rowCut n
    · have heq : aliveWeight n i =
        fun w => if w ∈ {w | InverseMesh74de.suffixStop (meshT n) (rowCut n) i w ≠ ⊤}
          then (1 : Real) else 0 := by
        funext w
        simp [aliveWeight, hi]
      rw [heq]
      exact Measurable.ite (hAliveSet n i) measurable_const measurable_const
    · simp [aliveWeight, hi]
  have hWeightStrong (n i : Nat) :
      StronglyMeasurable[rowFiltration n i] (aliveWeight n i) :=
    (hWeightMeas n i).stronglyMeasurable

  have hRewardLpL (n i : Nat) : MemLp (rewardL n i) 2 P := by
    have hstrong :=
      (hObservedL n i).mono ((rowFiltration n).le (i+1))
    have hnorm : ∀ᵐ w ∂P, ‖rewardL n i w‖ ≤ meshReal n := by
      filter_upwards [hRewardBoundsL n i] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg hw.1]
      exact hw.2
    exact MeasureTheory.MemLp.of_bound hstrong.aestronglyMeasurable (meshReal n) hnorm
  have hRewardLpA (n i : Nat) : MemLp (rewardA n i) 2 P := by
    have hstrong :=
      (hObservedA n i).mono ((rowFiltration n).le (i+1))
    have hnorm : ∀ᵐ w ∂P, ‖rewardA n i w‖ ≤ meshReal n := by
      filter_upwards [hRewardBoundsA n i] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg hw.1]
      exact hw.2
    exact MeasureTheory.MemLp.of_bound hstrong.aestronglyMeasurable (meshReal n) hnorm

  have hMeanLpL (n i : Nat) : MemLp (fun w => rateL n * aliveWeight n i w) 2 P := by
    have hstrong : StronglyMeasurable[rowFiltration n i]
        (fun w => rateL n * aliveWeight n i w) := (hWeightStrong n i).const_mul (rateL n)
    have hstrong' := hstrong.mono ((rowFiltration n).le i)
    have hnorm : ∀ᵐ w ∂P, ‖rateL n * aliveWeight n i w‖ ≤ meshReal n := by
      filter_upwards [Eventually.of_forall (fun _ : Omega => hRateBoundsL n)] with w hr
      by_cases hi : i < rowCut n
      · by_cases ht : InverseMesh74de.suffixStop (meshT n) (rowCut n) i w = ⊤
        · simp [aliveWeight, hi, ht]
          positivity
        · simpa [aliveWeight, hi, ht, Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2
      · simp [aliveWeight, hi]
        positivity
    exact MeasureTheory.MemLp.of_bound hstrong'.aestronglyMeasurable (meshReal n) hnorm
  have hMeanLpA (n i : Nat) : MemLp (fun w => rateA n * aliveWeight n i w) 2 P := by
    have hstrong : StronglyMeasurable[rowFiltration n i]
        (fun w => rateA n * aliveWeight n i w) := (hWeightStrong n i).const_mul (rateA n)
    have hstrong' := hstrong.mono ((rowFiltration n).le i)
    have hnorm : ∀ᵐ w ∂P, ‖rateA n * aliveWeight n i w‖ ≤ meshReal n := by
      filter_upwards [Eventually.of_forall (fun _ : Omega => hRateBoundsA n)] with w hr
      by_cases hi : i < rowCut n
      · by_cases ht : InverseMesh74de.suffixStop (meshT n) (rowCut n) i w = ⊤
        · simp [aliveWeight, hi, ht]
          positivity
        · simpa [aliveWeight, hi, ht, Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2
      · simp [aliveWeight, hi]
        positivity
    exact MeasureTheory.MemLp.of_bound hstrong'.aestronglyMeasurable (meshReal n) hnorm

  have hZoriginal (s : NNReal) : ∀ᵐ w ∂P,
      Zmesh s w = OriginalLocalTimeTriple X L w := by
    rcases hMeshSpec s with ⟨_, _, _, _, _, hz, _⟩
    exact hz

  have hCoordinateMeanL (n i : Nat) :
      P[rewardL n i | rowFiltration n i] =ᵐ[P]
        fun w => rateL n * aliveWeight n i w := by
    by_cases hi : i < rowCut n
    · let s := meshLevel n i
      let d := meshNN n
      let alive : Set Omega :=
        {w | InverseMesh74de.suffixStop (meshT n) (rowCut n) i w ≠ ⊤}
      let v : Omega → Real := fun w =>
        (pathReward d (G (Vmesh s w))).1
      let z : Omega → Real := fun w =>
        (pathReward d (G (Zmesh s w))).1
      have hVMeas : Measurable (fun w => pathReward d (G (Vmesh s w))) := by
        rcases hMeshSpec s with ⟨_, _, hVm, _, _, _, _⟩
        exact (hPathRewardMeas d).comp (hG.comp hVm)
      have hZMeas : Measurable (fun w => pathReward d (G (Zmesh s w))) := by
        rcases hMeshSpec s with ⟨_, _, _, hZm, _, _, _⟩
        exact (hPathRewardMeas d).comp (hG.comp hZm)
      have hvMeas : Measurable v := hVMeas.fst
      have hzMeas : Measurable z := hZMeas.fst
      have hAE : alive.indicator v =ᵐ[P] rewardL n i := by
        filter_upwards [hEndpointL n i hi] with w hw
        simpa [v, d, s, alive, hi, Set.indicator, Set.mem_setOf_eq] using hw
      have hI : Integrable (alive.indicator v) P := by
        have hR := (hRewardLpL n i).integrable (by norm_num)
        exact hR.congr hAE.symm
      have hLaw : ∀ H : Set Omega,
          MeasurableSet[InformationAtStop stopFiltration (meshT n i)] H →
          (P.restrict {w | w ∈ H ∧ meshT n i w ≠ ⊤}).map
              (fun w => pathReward d (G (Vmesh s w))) =
            P {w | w ∈ H ∧ meshT n i w ≠ ⊤} •
              P.map (fun w => pathReward d (G (Zmesh s w))) := by
        intro H hH
        exact hRewardMapAt s d H hH
      have hCond := InverseMesh74de.mean_on_row P stopFiltration hStopFiltration
        (meshT n) (hMeshStop n) (hMeshOrder n) (rowCut n) i hi.le
        (fun w => pathReward d (G (Vmesh s w)))
        (fun w => pathReward d (G (Zmesh s w))) hVMeas hZMeas
        Prod.fst (by fun_prop) hI hLaw
      have hRate : ∫ w, z w ∂P = rateL n := by
        apply integral_congr_ae
        filter_upwards [hZoriginal s, hZoriginal 0] with w hs h0
        simp [z, d, s, hs, h0, rateL]
      have hCond' :=
        (MeasureTheory.condExp_congr_ae (m := rowFiltration n i) hAE.symm).trans hCond
      filter_upwards [hCond'] with w hw
      rw [hRate] at hw
      simpa [aliveWeight, alive, hi, Set.indicator, Set.mem_setOf_eq] using hw
    · simp [rewardL, aliveWeight, hi]

  have hCoordinateMeanA (n i : Nat) :
      P[rewardA n i | rowFiltration n i] =ᵐ[P]
        fun w => rateA n * aliveWeight n i w := by
    by_cases hi : i < rowCut n
    · let s := meshLevel n i
      let d := meshNN n
      let alive : Set Omega :=
        {w | InverseMesh74de.suffixStop (meshT n) (rowCut n) i w ≠ ⊤}
      let v : Omega → Real := fun w =>
        (pathReward d (G (Vmesh s w))).2
      let z : Omega → Real := fun w =>
        (pathReward d (G (Zmesh s w))).2
      have hVMeas : Measurable (fun w => pathReward d (G (Vmesh s w))) := by
        rcases hMeshSpec s with ⟨_, _, hVm, _, _, _, _⟩
        exact (hPathRewardMeas d).comp (hG.comp hVm)
      have hZMeas : Measurable (fun w => pathReward d (G (Zmesh s w))) := by
        rcases hMeshSpec s with ⟨_, _, _, hZm, _, _, _⟩
        exact (hPathRewardMeas d).comp (hG.comp hZm)
      have hvMeas : Measurable v := hVMeas.snd
      have hzMeas : Measurable z := hZMeas.snd
      have hAE : alive.indicator v =ᵐ[P] rewardA n i := by
        filter_upwards [hEndpointA n i hi] with w hw
        simpa [v, d, s, alive, hi, Set.indicator, Set.mem_setOf_eq] using hw
      have hI : Integrable (alive.indicator v) P := by
        have hR := (hRewardLpA n i).integrable (by norm_num)
        exact hR.congr hAE.symm
      have hLaw : ∀ H : Set Omega,
          MeasurableSet[InformationAtStop stopFiltration (meshT n i)] H →
          (P.restrict {w | w ∈ H ∧ meshT n i w ≠ ⊤}).map
              (fun w => pathReward d (G (Vmesh s w))) =
            P {w | w ∈ H ∧ meshT n i w ≠ ⊤} •
              P.map (fun w => pathReward d (G (Zmesh s w))) := by
        intro H hH
        exact hRewardMapAt s d H hH
      have hCond := InverseMesh74de.mean_on_row P stopFiltration hStopFiltration
        (meshT n) (hMeshStop n) (hMeshOrder n) (rowCut n) i hi.le
        (fun w => pathReward d (G (Vmesh s w)))
        (fun w => pathReward d (G (Zmesh s w))) hVMeas hZMeas
        Prod.snd (by fun_prop) hI hLaw
      have hRate : ∫ w, z w ∂P = rateA n := by
        apply integral_congr_ae
        filter_upwards [hZoriginal s, hZoriginal 0] with w hs h0
        simp [z, d, s, hs, h0, rateA]
      have hCond' :=
        (MeasureTheory.condExp_congr_ae (m := rowFiltration n i) hAE.symm).trans hCond
      filter_upwards [hCond'] with w hw
      rw [hRate] at hw
      simpa [aliveWeight, alive, hi, Set.indicator, Set.mem_setOf_eq] using hw
    · simp [rewardA, aliveWeight, hi]

  let coordL : InverseMesh74de.Coordinate P rowFiltration meshReal rateL aliveWeight :=
    ⟨rewardL, hRewardLpL, hMeanLpL, hObservedL,
      fun n i => by
        exact (hWeightStrong n i).const_mul (rateL n),
      hCoordinateMeanL, hRewardBoundsL⟩
  let coordA : InverseMesh74de.Coordinate P rowFiltration meshReal rateA aliveWeight :=
    ⟨rewardA, hRewardLpA, hMeanLpA, hObservedA,
      fun n i => by
        exact (hWeightStrong n i).const_mul (rateA n),
      hCoordinateMeanA, hRewardBoundsA⟩

  have hTmeshZero : ∀ᵐ w ∂P, Tmesh 0 w = 0 := by
    filter_upwards [hMeshInverse 0, hAsupport.2, hL.2.2.1] with
      w hInv hApositive hLpath
    have hCzero : C 0 w = 0 := by
      simp [C, hLpath.2.2.1, (hApath w).1]
    have hcross : {t : NNReal | 0 < C t w} = Set.Ioi 0 := by
      ext t
      constructor
      · intro ht
        by_contra htn
        have ht0 : t = 0 := le_antisymm (le_of_not_gt htn) (zero_le)
        subst t
        simpa [hCzero] using ht
      · intro ht
        exact lt_of_lt_of_le (hApositive t ht) (by simp [C])
    have hzero : inverseLocalTime C 0 w = 0 := by
      unfold inverseLocalTime
      rw [hcross, ← WithTop.coe_sInf' Set.nonempty_Ioi bddBelow_Ioi, csInf_Ioi]
      simp
    exact hInv.trans hzero

  have hStartValueA : ∀ᵐ w ∂P,
      (InverseMesh74de.stoppedClock A (Tmesh 0) w).toReal = 0 := by
    filter_upwards [hTmeshZero] with w htime
    rw [InverseMesh74de.stoppedClock_finite A (Tmesh 0) w 0 htime
      (hApath w).2.1 (hApath w).2.2 (hApath w).1]
    simp [(hApath w).1]
  have hStartValueL : ∀ᵐ w ∂P,
      (InverseMesh74de.stoppedClock L (Tmesh 0) w).toReal = 0 := by
    filter_upwards [hTmeshZero, hL.2.2.1] with w htime hLpath
    rw [InverseMesh74de.stoppedClock_finite L (Tmesh 0) w 0 htime
      hLpath.2.1 hLpath.1 hLpath.2.2.1]
    simp [hLpath.2.2.1]

  let level (p : ℕ × ℕ) : NNReal := meshLevel p.2 p.1
  let length (p : ℕ × ℕ) (n : ℕ) : ℕ :=
    if p.2 ≤ n then p.1 * 2^(n-p.2) else 0
  have hpower (k n : ℕ) (hkn : k ≤ n) :
      (2 : NNReal)^(n-k) * (1/2 : NNReal)^n = (1/2 : NNReal)^k := by
    have hsplit : n-k+k=n := Nat.sub_add_cancel hkn
    have hhalf : (1/2 : NNReal)^n =
        (1/2 : NNReal)^(n-k) * (1/2 : NNReal)^k := by
      conv_lhs => rw [← hsplit, pow_add]
    rw [hhalf]
    calc
      (2 : NNReal)^(n-k) *
          ((1/2 : NNReal)^(n-k) * (1/2 : NNReal)^k) =
          ((2 : NNReal)^(n-k) * (1/2 : NNReal)^(n-k)) * (1/2 : NNReal)^k := by
            rw [← mul_assoc]
      _ = ((2 : NNReal) * (1/2 : NNReal))^(n-k) * (1/2 : NNReal)^k := by
            rw [← mul_pow]
      _ = (1/2 : NNReal)^k := by norm_num
  have hlevel (p : ℕ × ℕ) (n : ℕ) (hkn : p.2 ≤ n) :
      meshLevel n (p.1 * 2^(n-p.2)) = level p := by
    dsimp [meshLevel, meshNN, level]
    push_cast
    rw [mul_assoc, hpower p.2 n hkn]
  have hmeshCast (n i : ℕ) :
      ((meshLevel n i : NNReal) : ℝ) = (i : ℝ) * meshReal n := by
    simp [meshLevel, meshNN, meshReal]
  have hwidth (n : ℕ) : 0 ≤ meshReal n := by positivity
  have hsumWidth : Summable meshReal := by
    have hg := summable_geometric_of_norm_lt_one
      (by norm_num : ‖(1/2 : ℝ)‖ < 1)
    simpa [meshReal, meshNN] using hg
  have hcap (p : ℕ × ℕ) (n : ℕ) :
      (length p n : ℝ) * meshReal n ≤ (level p : ℝ) := by
    by_cases hkn : p.2 ≤ n
    · rw [show length p n = p.1 * 2^(n-p.2) by simp [length, hkn],
        ← hmeshCast, hlevel p n hkn]
    · simp [length, hkn, level, meshLevel, meshNN]
  let U (p : ℕ × ℕ) (w : Omega) : ℝ :=
    (InverseMesh74de.stoppedClock L (Tmesh (level p)) w).toReal
  let V (p : ℕ × ℕ) (w : Omega) : ℝ :=
    (InverseMesh74de.stoppedClock A (Tmesh (level p)) w).toReal
  have hstoppedClockEq (W : NNReal → Omega → NNReal)
      (S T : Omega → WithTop NNReal) (w : Omega) (h : S w = T w) :
      InverseMesh74de.stoppedClock W S w = InverseMesh74de.stoppedClock W T w := by
    unfold InverseMesh74de.stoppedClock
    apply iSup_congr
    intro q
    apply if_congr
    · rw [h]
    · rfl
    · rfl

  have hlengthCut (p : ℕ × ℕ) (n : ℕ) (hkn : p.2 ≤ n) (hmn : p.1 ≤ n) :
      length p n < rowCut n := by
    rw [show length p n = p.1 * 2^(n-p.2) by simp [length, hkn]]
    have hpow : 2^(n-p.2) ≤ 2^n :=
      Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n p.2)
    calc
      p.1 * 2^(n-p.2) < (n+1) * 2^(n-p.2) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by norm_num))
      _ ≤ (n+1) * 2^n := Nat.mul_le_mul_left _ hpow
  have hsumLimitL (p : ℕ × ℕ) (n : ℕ) (hkn : p.2 ≤ n) (hmn : p.1 ≤ n) :
      ∀ᵐ w ∂P,
        (∑ i ∈ Finset.range (length p n), rewardL n i w) = U p w := by
    have hcut := hlengthCut p n hkn hmn
    filter_upwards [hStartValueL, hMeshOrder n,
      InverseMesh74de.suffixStop_ae P (meshT n) (hMeshOrder n) (rowCut n) 0 (by omega),
      InverseMesh74de.suffixStop_ae P (meshT n) (hMeshOrder n) (rowCut n)
        (length p n) hcut.le] with w hstart horder hzero hlast
    let g (i : ℕ) :=
      (InverseMesh74de.stoppedClock L
        (InverseMesh74de.suffixStop (meshT n) (rowCut n) i) w).toReal
    have htel (q : ℕ) :
        (∑ i ∈ Finset.range q, (g (i+1) - g i)) = g q - g 0 := by
      induction q with
      | zero => simp
      | succ q ih =>
          rw [Finset.sum_range_succ, ih]
          ring
    have hrewrite :
        (∑ i ∈ Finset.range (length p n), rewardL n i w) =
          ∑ i ∈ Finset.range (length p n), (g (i+1) - g i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hii : i < rowCut n :=
        (Finset.mem_range.mp hi).trans hcut
      simp [rewardL, hii, g]
    have hgzero : g 0 = 0 := by
      dsimp [g]
      rw [hstoppedClockEq L _ _ w hzero]
      have hmesh0 : meshT n 0 = Tmesh 0 := by simp [meshT, meshLevel]
      rw [hmesh0]
      exact hstart
    have hglast : g (length p n) = U p w := by
      dsimp [g, U]
      rw [hstoppedClockEq L _ _ w hlast]
      have hmeshLast : meshT n (length p n) = Tmesh (level p) := by
        dsimp [meshT]
        rw [show length p n = p.1 * 2^(n-p.2) by simp [length, hkn]]
        exact congrArg Tmesh (hlevel p n hkn)
      rw [hmeshLast]
    rw [hrewrite, htel, hglast, hgzero]
    simp
  have hsumLimitA (p : ℕ × ℕ) (n : ℕ) (hkn : p.2 ≤ n) (hmn : p.1 ≤ n) :
      ∀ᵐ w ∂P,
        (∑ i ∈ Finset.range (length p n), rewardA n i w) = V p w := by
    have hcut := hlengthCut p n hkn hmn
    filter_upwards [hStartValueA, hMeshOrder n,
      InverseMesh74de.suffixStop_ae P (meshT n) (hMeshOrder n) (rowCut n) 0 (by omega),
      InverseMesh74de.suffixStop_ae P (meshT n) (hMeshOrder n) (rowCut n)
        (length p n) hcut.le] with w hstart horder hzero hlast
    let g (i : ℕ) :=
      (InverseMesh74de.stoppedClock A
        (InverseMesh74de.suffixStop (meshT n) (rowCut n) i) w).toReal
    have htel (q : ℕ) :
        (∑ i ∈ Finset.range q, (g (i+1) - g i)) = g q - g 0 := by
      induction q with
      | zero => simp
      | succ q ih =>
          rw [Finset.sum_range_succ, ih]
          ring
    have hrewrite :
        (∑ i ∈ Finset.range (length p n), rewardA n i w) =
          ∑ i ∈ Finset.range (length p n), (g (i+1) - g i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hii : i < rowCut n :=
        (Finset.mem_range.mp hi).trans hcut
      simp [rewardA, hii, g]
    have hgzero : g 0 = 0 := by
      dsimp [g]
      rw [hstoppedClockEq A _ _ w hzero]
      have hmesh0 : meshT n 0 = Tmesh 0 := by simp [meshT, meshLevel]
      rw [hmesh0]
      exact hstart
    have hglast : g (length p n) = V p w := by
      dsimp [g, V]
      rw [hstoppedClockEq A _ _ w hlast]
      have hmeshLast : meshT n (length p n) = Tmesh (level p) := by
        dsimp [meshT]
        rw [show length p n = p.1 * 2^(n-p.2) by simp [length, hkn]]
        exact congrArg Tmesh (hlevel p n hkn)
      rw [hmeshLast]
    rw [hrewrite, htel, hglast, hgzero]
    simp
  have hUlimit (p : ℕ × ℕ) : ∀ᵐ w ∂P,
      Tendsto (fun n => ∑ i ∈ Finset.range (length p n), rewardL n i w)
        atTop (𝓝 (U p w)) := by
    let N := max p.1 p.2
    have hEq (n : ℕ) : ∀ᵐ w ∂P,
        N ≤ n → (∑ i ∈ Finset.range (length p n), rewardL n i w) = U p w := by
      by_cases hN : N ≤ n
      · have hn : p.2 ≤ n ∧ p.1 ≤ n := by dsimp [N] at hN; omega
        exact (hsumLimitL p n hn.1 hn.2).mono fun _ h _ => h
      · exact ae_of_all _ fun _ h => (hN h).elim
    have hAll := ae_all_iff.mpr hEq
    filter_upwards [hAll] with w hw
    have hevent :
        (fun n => ∑ i ∈ Finset.range (length p n), rewardL n i w) =ᶠ[atTop]
          fun _ => U p w := by
      filter_upwards [eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
      exact hw n hn
    exact Filter.Tendsto.congr' hevent.symm tendsto_const_nhds
  have hVlimit (p : ℕ × ℕ) : ∀ᵐ w ∂P,
      Tendsto (fun n => ∑ i ∈ Finset.range (length p n), rewardA n i w)
        atTop (𝓝 (V p w)) := by
    let N := max p.1 p.2
    have hEq (n : ℕ) : ∀ᵐ w ∂P,
        N ≤ n → (∑ i ∈ Finset.range (length p n), rewardA n i w) = V p w := by
      by_cases hN : N ≤ n
      · have hn : p.2 ≤ n ∧ p.1 ≤ n := by dsimp [N] at hN; omega
        exact (hsumLimitA p n hn.1 hn.2).mono fun _ h _ => h
      · exact ae_of_all _ fun _ h => (hN h).elim
    have hAll := ae_all_iff.mpr hEq
    filter_upwards [hAll] with w hw
    have hevent :
        (fun n => ∑ i ∈ Finset.range (length p n), rewardA n i w) =ᶠ[atTop]
          fun _ => V p w := by
      filter_upwards [eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
      exact hw n hn
    exact Filter.Tendsto.congr' hevent.symm tendsto_const_nhds
  have hU (p : ℕ × ℕ) : ∀ᵐ w ∂P,
      Tendsto (fun n => ∑ i ∈ Finset.range (length p n), coordL.reward n i w)
        atTop (𝓝 (U p w)) := by
    simpa [coordL] using hUlimit p
  have hV (p : ℕ × ℕ) : ∀ᵐ w ∂P,
      Tendsto (fun n => ∑ i ∈ Finset.range (length p n), coordA.reward n i w)
        atTop (𝓝 (V p w)) := by
    simpa [coordA] using hVlimit p

  have hlevelReal (p : ℕ × ℕ) :
      (level p : ℝ) = (p.1 : ℝ) / (2 : ℝ)^p.2 := by
    simp [level, meshLevel, meshNN, one_div, div_eq_mul_inv]
  have hAllInverse : ∀ᵐ w ∂P, ∀ p : ℕ × ℕ,
      Tmesh (level p) w = inverseLocalTime C (level p) w := by
    apply ae_all_iff.mpr
    intro p
    exact hMeshInverse (level p)
  have hReferencePos : ∃ p : ℕ × ℕ, 0 < P {w | 0 < U p w} := by
    obtain ⟨t, hnonzero⟩ := hL.2.2.2.1
    have hlocal : 0 < P {w | 0 < L t w} := by
      have heq : {w | 0 < L t w} = {w | L t w ≠ 0} := by
        ext w
        simp only [Set.mem_setOf_eq]
        exact pos_iff_ne_zero
      rw [heq]
      exact hnonzero
    by_contra hnone
    have hzero (p : ℕ × ℕ) : P {w | 0 < U p w} = 0 := by
      apply le_antisymm
      · exact le_of_not_gt (fun hp => hnone ⟨p, hp⟩)
      · exact bot_le
    have hnot (p : ℕ × ℕ) : ∀ᵐ w ∂P, ¬ 0 < U p w := by
      rw [ae_iff]
      simpa using hzero p
    have hnotAll : ∀ᵐ w ∂P, ∀ p : ℕ × ℕ, ¬ 0 < U p w :=
      ae_all_iff.mpr hnot
    have hfalse : ∀ᵐ w ∂P, ¬ 0 < L t w := by
      filter_upwards [hL.2.2.1, hAllInverse, hnotAll] with w hLpath hInv hUzero
      intro hLt
      have hgap : (A t w : ℝ) < (C t w : ℝ) := by
        dsimp [C]
        have hLpositive : (0 : ℝ) < (L t w : ℝ) := by exact_mod_cast hLt
        linarith
      obtain ⟨k, m, hAk, hCk⟩ :=
        exists_dyadic_between (show 0 ≤ (A t w : ℝ) by positivity) hgap
      let p : ℕ × ℕ := (m, k)
      have hAr : (A t w : ℝ) < (level p : ℝ) := by
        rw [hlevelReal]
        simpa [p] using hAk
      have hCr : (level p : ℝ) < (C t w : ℝ) := by
        rw [hlevelReal]
        simpa [p] using hCk
      have hcross : level p < C t w := by exact_mod_cast hCr
      have hInvLe : inverseLocalTime C (level p) w ≤ (t : WithTop NNReal) := by
        dsimp [inverseLocalTime]
        exact sInf_le ⟨t, hcross, rfl⟩
      have hTLe : Tmesh (level p) w ≤ (t : WithTop NNReal) := by
        rw [hInv p]
        exact hInvLe
      have hfinite : Tmesh (level p) w ≠ ⊤ :=
        ne_top_of_le_ne_top
          (WithTop.coe_ne_top : (t : WithTop NNReal) ≠ ⊤) hTLe
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hfinite
      have htu : u ≤ t := by
        have htu' : (u : WithTop NNReal) ≤ (t : WithTop NNReal) := by
          calc
            (u : WithTop NNReal) = Tmesh (level p) w := hu
            _ ≤ (t : WithTop NNReal) := hTLe
        exact WithTop.coe_le_coe.mp htu'
      have hunit : inverseLocalTime (fun v (_ : Unit) => C v w) (level p) () =
          (u : WithTop NNReal) := by
        calc
          inverseLocalTime (fun v (_ : Unit) => C v w) (level p) () =
              inverseLocalTime C (level p) w := rfl
          _ = Tmesh (level p) w := (hInv p).symm
          _ = (u : WithTop NNReal) := hu.symm
      have hCvalue : C u w = level p := by
        exact InverseMesh74de.value_at_inverse (fun v => C v w)
          ((hLpath.2.1).add (hApath w).2.1)
          (hLpath.1.add (hApath w).2.2)
          (by simp [C, hLpath.2.2.1, (hApath w).1]) (level p) u hunit
      have hAup : A u w ≤ A t w := (hApath w).2.1 htu
      have hAurun : A u w < level p := by
        exact_mod_cast (hAup.trans_lt (by exact_mod_cast hAr))
      have hLupos : 0 < (L u w : ℝ) := by
        have hsum : (L u w : ℝ) + (A u w : ℝ) = (level p : ℝ) := by
          exact_mod_cast hCvalue
        have hAurun' : (A u w : ℝ) < (level p : ℝ) := by exact_mod_cast hAurun
        linarith
      have huT : Tmesh (level p) w = (u : WithTop NNReal) := hu.symm
      have hUvalue : U p w = (L u w : ℝ) := by
        dsimp [U]
        rw [InverseMesh74de.stoppedClock_finite L (Tmesh (level p)) w u huT
          hLpath.2.1 hLpath.1 hLpath.2.2.1]
        simp
      exact hUzero p (by rw [hUvalue]; exact hLupos)
    have hnull : P {w | 0 < L t w} = 0 := by
      simpa [pos_iff_ne_zero] using (ae_iff.mp hfalse)
    exact (ne_of_gt hlocal) hnull

  have hUmeas (p : ℕ × ℕ) : Measurable (U p) := by
    dsimp [U]
    exact (ENNReal.measurable_toReal.comp
      (InverseMesh74de.stoppedClock_measurable stopFiltration hStopFiltration L
        hLStopMeas (Tmesh (level p)) (hMeshSpec (level p)).1)).mono inf_le_right le_rfl
  have hUnonneg (p : ℕ × ℕ) : ∀ᵐ w ∂P, 0 ≤ U p w :=
    Eventually.of_forall fun _ => by
      dsimp [U]
      exact ENNReal.toReal_nonneg
  have hUbound (p : ℕ × ℕ) : ∀ᵐ w ∂P,
      ‖U p w‖ ≤ (level p : ℝ) := by
    filter_upwards [hTmeshZero, hStartValueL,
      hShiftRewardBounds 0 (level p), hJointIncrements 0 (level p)]
      with w hzero hstart hbounds hincrement
    have hfinite : Tmesh 0 w ≠ ⊤ := by rw [hzero]; exact WithTop.coe_ne_top
    have hUreward : U p w = (pathReward (level p) (G (Vmesh 0 w))).1 := by
      have hfirst := congrArg Prod.fst hincrement
      rw [if_neg hfinite] at hfirst
      dsimp [endpointDifference] at hfirst
      rw [hstart] at hfirst
      simpa [U] using hfirst
    have hupper : U p w ≤ (level p : ℝ) := by
      rw [hUreward]
      exact (hbounds hfinite).1.2
    rw [Real.norm_eq_abs, abs_of_nonneg (ENNReal.toReal_nonneg)]
    exact hupper
  have hULp (p : ℕ × ℕ) : MemLp (U p) 2 P :=
    MeasureTheory.MemLp.of_bound (hUmeas p).aestronglyMeasurable
      (level p : ℝ) (hUbound p)
  have hUInt (p : ℕ × ℕ) : Integrable (U p) P :=
    (hULp p).integrable (by norm_num)
  obtain ⟨p₀, hp₀⟩ := hReferencePos
  have hsupport : 0 < P (Function.support (U p₀)) := by
    apply lt_of_lt_of_le hp₀
    apply measure_mono
    intro w hw
    simp only [Set.mem_setOf_eq] at hw
    simpa [Function.mem_support] using ne_of_gt hw
  have hmean : 0 < ∫ w, U p₀ w ∂P :=
    (integral_pos_iff_support_of_nonneg_ae (hUnonneg p₀) (hUInt p₀)).2 hsupport
  have hVnonneg : ∀ᵐ w ∂P, 0 ≤ V p₀ w :=
    Eventually.of_forall fun _ => by
      dsimp [V]
      exact ENNReal.toReal_nonneg
  obtain ⟨a, ha⟩ := InverseMesh74de.common_ratio P coordL coordA
    hwidth hsumWidth length (fun p => (level p : ℝ)) hcap U V hU hV p₀ hp₀
    hVnonneg hmean

  -- The two coordinates use the same predictable alive count, so their
  -- dyadic inverse-level limits have one common nonnegative ratio.
  refine ⟨a, ?_⟩
  filter_upwards [hL.2.2.1, hAllInverse, ha] with w hLpath hInv hratio
  intro t
  have hLevelValues (p : ℕ × ℕ) (hcross : level p < C t w) :
      ∃ u : NNReal, u ≤ t ∧ C u w = level p ∧
        U p w = (L u w : ℝ) ∧ V p w = (A u w : ℝ) := by
    have hInvLe : inverseLocalTime C (level p) w ≤ (t : WithTop NNReal) := by
      dsimp [inverseLocalTime]
      exact sInf_le ⟨t, hcross, rfl⟩
    have hTLe : Tmesh (level p) w ≤ (t : WithTop NNReal) := by
      rw [hInv p]
      exact hInvLe
    have hfinite : Tmesh (level p) w ≠ ⊤ :=
      ne_top_of_le_ne_top
        (WithTop.coe_ne_top : (t : WithTop NNReal) ≠ ⊤) hTLe
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hfinite
    have htu : u ≤ t := by
      have htu' : (u : WithTop NNReal) ≤ (t : WithTop NNReal) := by
        calc
          (u : WithTop NNReal) = Tmesh (level p) w := hu
          _ ≤ (t : WithTop NNReal) := hTLe
      exact WithTop.coe_le_coe.mp htu'
    have hunit : inverseLocalTime (fun v (_ : Unit) => C v w) (level p) () =
        (u : WithTop NNReal) := by
      calc
        inverseLocalTime (fun v (_ : Unit) => C v w) (level p) () =
            inverseLocalTime C (level p) w := rfl
        _ = Tmesh (level p) w := (hInv p).symm
        _ = (u : WithTop NNReal) := hu.symm
    have hCvalue : C u w = level p :=
      InverseMesh74de.value_at_inverse (fun v => C v w)
        (hLpath.2.1.add (hApath w).2.1)
        (hLpath.1.add (hApath w).2.2)
        (by simp [C, hLpath.2.2.1, (hApath w).1]) (level p) u hunit
    have hUvalue : U p w = (L u w : ℝ) := by
      dsimp [U]
      rw [InverseMesh74de.stoppedClock_finite L (Tmesh (level p)) w u hu.symm
        hLpath.2.1 hLpath.1 hLpath.2.2.1]
      simp
    have hVvalue : V p w = (A u w : ℝ) := by
      dsimp [V]
      rw [InverseMesh74de.stoppedClock_finite A (Tmesh (level p)) w u hu.symm
        (hApath w).2.1 (hApath w).2.2 (hApath w).1]
      simp
    exact ⟨u, htu, hCvalue, hUvalue, hVvalue⟩
  by_cases hCzero : C t w = 0
  · have hzero : L t w = 0 ∧ A t w = 0 := by
      have hsum : L t w + A t w = 0 := by simpa [C] using hCzero
      exact add_eq_zero.mp hsum
    simp [hzero.1, hzero.2]
  · have hCpos : 0 < (C t w : ℝ) := by
      have : 0 < C t w := pos_iff_ne_zero.mpr hCzero
      exact_mod_cast this
    let d : ℝ := (A t w : ℝ) - (a : ℝ) * (L t w : ℝ)
    have hDzero : d = 0 := by
      by_contra hne
      have hA0 : 0 ≤ (A t w : ℝ) := by positivity
      have hL0 : 0 ≤ (L t w : ℝ) := by positivity
      have ha0 : 0 ≤ (a : ℝ) := by positivity
      have hAleC : (A t w : ℝ) ≤ (C t w : ℝ) := by
        dsimp [C]
        linarith
      have hLleC : (L t w : ℝ) ≤ (C t w : ℝ) := by
        dsimp [C]
        linarith
      rcases lt_or_gt_of_ne hne with hDneg | hDpos
      · have haPos : 0 < (a : ℝ) := by
          by_contra hnot
          have haeq : (a : ℝ) = 0 := le_antisymm (le_of_not_gt hnot) ha0
          have hdnonneg : 0 ≤ d := by
            dsimp [d]
            rw [haeq]
            simp
          exact not_lt_of_ge hdnonneg hDneg
        have hDabsBound : -d ≤ (a : ℝ) * (C t w : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hLleC ha0
          dsimp [d]
          linarith
        let δ : ℝ := (-d) / (2 * (a : ℝ))
        have hδpos : 0 < δ := by
          dsimp [δ]
          exact div_pos (neg_pos.mpr hDneg) (mul_pos (by norm_num) haPos)
        have hδle : δ ≤ (C t w : ℝ) / 2 := by
          dsimp [δ]
          apply (div_le_iff₀ (mul_pos (by norm_num) haPos)).2
          calc
            -d ≤ (a : ℝ) * (C t w : ℝ) := hDabsBound
            _ = ((C t w : ℝ) / 2) * (2 * (a : ℝ)) := by ring
        have hlow : 0 ≤ (C t w : ℝ) - δ := by linarith
        have hlowlt : (C t w : ℝ) - δ < (C t w : ℝ) := by linarith
        obtain ⟨k, m, hlowr, hhighr⟩ :=
          exists_dyadic_between hlow hlowlt
        let p : ℕ × ℕ := (m, k)
        have hlowLevel : (C t w : ℝ) - δ < (level p : ℝ) := by
          rw [hlevelReal]
          simpa [p] using hlowr
        have hhighLevel : (level p : ℝ) < (C t w : ℝ) := by
          rw [hlevelReal]
          simpa [p] using hhighr
        have hcross : level p < C t w := by exact_mod_cast hhighLevel
        obtain ⟨u, htu, hCu, hUu, hVu⟩ := hLevelValues p hcross
        have hAinc : 0 ≤ (A t w : ℝ) - (A u w : ℝ) := by
          exact sub_nonneg.mpr (by exact_mod_cast (hApath w).2.1 htu)
        have hLinc : 0 ≤ (L t w : ℝ) - (L u w : ℝ) := by
          exact sub_nonneg.mpr (by exact_mod_cast hLpath.2.1 htu)
        have hCeqU : (L u w : ℝ) + (A u w : ℝ) = (level p : ℝ) := by
          have hcu : L u w + A u w = level p := by simpa [C] using hCu
          exact_mod_cast hcu
        have hsumInc :
            (C t w : ℝ) - (level p : ℝ) =
              ((A t w : ℝ) - (A u w : ℝ)) + ((L t w : ℝ) - (L u w : ℝ)) := by
          dsimp [C]
          linarith
        have hAuRatio : (A u w : ℝ) = (a : ℝ) * (L u w : ℝ) := by
          have h := hratio p
          rw [hVu, hUu] at h
          exact h
        have hDdecomp : d =
            ((A t w : ℝ) - (A u w : ℝ)) -
              (a : ℝ) * ((L t w : ℝ) - (L u w : ℝ)) := by
          dsimp [d]
          linarith
        have hDleL : -d ≤ (a : ℝ) * ((L t w : ℝ) - (L u w : ℝ)) := by
          rw [hDdecomp]
          nlinarith [mul_nonneg ha0 hAinc]
        have hLincLe : (L t w : ℝ) - (L u w : ℝ) ≤
            (C t w : ℝ) - (level p : ℝ) := by linarith
        have hgap : (C t w : ℝ) - (level p : ℝ) < δ := by linarith
        have hmulGap : (a : ℝ) * ((C t w : ℝ) - (level p : ℝ)) <
            (a : ℝ) * δ := mul_lt_mul_of_pos_left hgap haPos
        have hdeltaMul : (a : ℝ) * δ = -d / 2 := by
          dsimp [δ]
          field_simp [ne_of_gt haPos]
        have hbad : -d < -d / 2 := by
          calc
            -d ≤ (a : ℝ) * ((L t w : ℝ) - (L u w : ℝ)) := hDleL
            _ ≤ (a : ℝ) * ((C t w : ℝ) - (level p : ℝ)) :=
              mul_le_mul_of_nonneg_left hLincLe ha0
            _ < (a : ℝ) * δ := hmulGap
            _ = -d / 2 := hdeltaMul
        linarith [hDneg]
      · have hDleC : d ≤ (C t w : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hLleC ha0
          dsimp [d]
          nlinarith [hmul]
        let δ : ℝ := d / 2
        have hδpos : 0 < δ := by dsimp [δ]; linarith
        have hlow : 0 ≤ (C t w : ℝ) - δ := by
          dsimp [δ]
          linarith [hDleC]
        have hlowlt : (C t w : ℝ) - δ < (C t w : ℝ) := by linarith
        obtain ⟨k, m, hlowr, hhighr⟩ :=
          exists_dyadic_between hlow hlowlt
        let p : ℕ × ℕ := (m, k)
        have hlowLevel : (C t w : ℝ) - δ < (level p : ℝ) := by
          rw [hlevelReal]
          simpa [p] using hlowr
        have hhighLevel : (level p : ℝ) < (C t w : ℝ) := by
          rw [hlevelReal]
          simpa [p] using hhighr
        have hcross : level p < C t w := by exact_mod_cast hhighLevel
        obtain ⟨u, htu, hCu, hUu, hVu⟩ := hLevelValues p hcross
        have hAinc : 0 ≤ (A t w : ℝ) - (A u w : ℝ) := by
          exact sub_nonneg.mpr (by exact_mod_cast (hApath w).2.1 htu)
        have hLinc : 0 ≤ (L t w : ℝ) - (L u w : ℝ) := by
          exact sub_nonneg.mpr (by exact_mod_cast hLpath.2.1 htu)
        have hCeqU : (L u w : ℝ) + (A u w : ℝ) = (level p : ℝ) := by
          have hcu : L u w + A u w = level p := by simpa [C] using hCu
          exact_mod_cast hcu
        have hsumInc :
            (C t w : ℝ) - (level p : ℝ) =
              ((A t w : ℝ) - (A u w : ℝ)) + ((L t w : ℝ) - (L u w : ℝ)) := by
          dsimp [C]
          linarith
        have hAuRatio : (A u w : ℝ) = (a : ℝ) * (L u w : ℝ) := by
          have h := hratio p
          rw [hVu, hUu] at h
          exact h
        have hDdecomp : d =
            ((A t w : ℝ) - (A u w : ℝ)) -
              (a : ℝ) * ((L t w : ℝ) - (L u w : ℝ)) := by
          dsimp [d]
          linarith
        have hDleA : d ≤ (A t w : ℝ) - (A u w : ℝ) := by
          rw [hDdecomp]
          nlinarith [mul_nonneg ha0 hLinc]
        have hAincLe : (A t w : ℝ) - (A u w : ℝ) ≤
            (C t w : ℝ) - (level p : ℝ) := by linarith
        have hgap : (C t w : ℝ) - (level p : ℝ) < δ := by linarith
        have hdeltaHalf : δ = d / 2 := rfl
        have hbad : d < d / 2 := by
          calc
            d ≤ (A t w : ℝ) - (A u w : ℝ) := hDleA
            _ ≤ (C t w : ℝ) - (level p : ℝ) := hAincLe
            _ < δ := hgap
            _ = d / 2 := hdeltaHalf
        linarith [hDpos]
    dsimp [d] at hDzero
    linarith
