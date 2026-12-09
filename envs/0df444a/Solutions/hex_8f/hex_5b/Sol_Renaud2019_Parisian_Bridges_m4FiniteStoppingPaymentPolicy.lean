-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FiniteStoppingPaymentPolicy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:08:21.335935+00:00
-- url     : https://prove2.me/submissions/4c2e1ed5-b595-4502-8101-ffeaacbdb326

import Theorems.hex_13.hex_f1.Thm_Renaud2019_Parisian_Bridges_m4FinitePaymentAdapted
import Theorems.hex_34.hex_3f.Thm_Renaud2019_Parisian_Bridges_m4PaymentInverseStieltjes
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Theorems.hex_d6.hex_ac.Thm_AvramDividend_Classical_avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Fed by funded payments at finitely many stopping instants, the
left-continuous cumulative strategy is an actual admissible policy and
its nonnegative payment measure is exactly the corresponding atoms. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (n : ℕ) (T : Fin n → Ω → ℝ≥0∞)
    (hT : ∀ i, IsStoppingTime 𝓕 (fun ω => (T i ω : WithTop ℝ≥0)))
    (d : Fin n → Ω → ℝ)
    (hd : ∀ i, Measurable[(hT i).measurableSpace] (d i))
    (hd0 : ∀ i ω, 0 ≤ d i ω)
    (hFund : ∀ (t : ℝ≥0) ω, (∑ i, if T i ω = (t:ℝ≥0∞) then d i ω else 0) ≤
      max 0 (x+L.X t ω-(∑ i, if T i ω < (t:ℝ≥0∞) then d i ω else 0))) :
    let D (t : ℝ≥0) (ω : Ω) := ∑ i, if T i ω < (t:ℝ≥0∞) then d i ω else 0
    IsParisianPolicy L x D ∧
    ∀ ω, (dividendMeasure D ω).restrict (Ici (0:ℝ)) = Measure.sum (fun i =>
      if T i ω < ⊤ then ENNReal.ofReal (d i ω) • Measure.dirac (T i ω).toReal else 0) := by
  classical
  dsimp only
  let D (t : ℝ≥0) (ω : Ω) := ∑ i, if T i ω < (t:ℝ≥0∞) then d i ω else 0
  obtain ⟨hD,hM,hR⟩ := Bridges.m4FinitePaymentAdapted n T hT d hd hd0
  let μ (ω : Ω) : Measure ℝ := (dividendMeasure D ω).restrict (Ici (0:ℝ))
  let ν (ω : Ω) : Measure ℝ := Measure.sum (fun i : Fin n =>
    if T i ω < ⊤ then ENNReal.ofReal (d i ω) • Measure.dirac (T i ω).toReal else 0)
  have he (ω : Ω) : μ ω = ν ω := by
    let A (t : ℝ≥0) := rightLimit D t ω
    have hMon : Monotone A := by
      intro s t hst
      change rightLimit D s ω ≤ rightLimit D t ω
      rw [hR s ω,hR t ω]
      apply Finset.sum_le_sum
      intro i _
      by_cases h : T i ω ≤ (s:ℝ≥0∞)
      · simp [h,h.trans (ENNReal.coe_le_coe.mpr hst)]
      · by_cases h' : T i ω ≤ (t:ℝ≥0∞) <;> simp [h,h',hd0 i ω]
    have hRight : ∀ t, ContinuousWithinAt A (Ici t) t :=
      dividendStrategy_rightLimit_rightContinuous D hD ω
    have hμ0 : μ ω (Iio (0:ℝ)) = 0 := by
      rw [show μ ω = (dividendMeasure D ω).restrict (Ici (0:ℝ)) from rfl,
        Measure.restrict_apply measurableSet_Iio]
      have h : Iio (0:ℝ) ∩ Ici 0 = ∅ :=
        eq_empty_iff_forall_notMem.2 (fun t ht => (not_le_of_gt (show t < 0 from ht.1)) (show 0 ≤ t from ht.2))
      rw [h,measure_empty]
    have hν0 : ν ω (Iio (0:ℝ)) = 0 := by
      dsimp only [ν]
      rw [Measure.sum_apply _ measurableSet_Iio]
      rw [tsum_fintype]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : T i ω < ⊤
      · simp [hi,Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Iio,ENNReal.toReal_nonneg]
      · simp [hi]
    have hμC (t : ℝ≥0) : μ ω (Icc (0:ℝ) (t:ℝ)) = ENNReal.ofReal (A t) := by
      rw [show μ ω = (dividendMeasure D ω).restrict (Ici (0:ℝ)) from rfl, Measure.restrict_apply measurableSet_Icc,
        inter_eq_left.mpr Icc_subset_Ici_self]
      exact avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD ω t
    have hνC (t : ℝ≥0) : ν ω (Icc (0:ℝ) (t:ℝ)) = ENNReal.ofReal (A t) := by
      dsimp only [ν]
      rw [Measure.sum_apply _ measurableSet_Icc,tsum_fintype,show A t = _ from hR t ω]
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro i _
        by_cases hi : T i ω < ⊤
        · have hI : ((T i ω).toReal ∈ Icc (0:ℝ) (t:ℝ)) ↔ T i ω ≤ (t:ℝ≥0∞) := by
            simp only [mem_Icc,ENNReal.toReal_nonneg,true_and]
            exact (ENNReal.toReal_le_toReal hi.ne ENNReal.coe_ne_top)
          by_cases h : T i ω ≤ (t:ℝ≥0∞)
          · simp [hi,h, hI.mpr h,Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Icc]
          · simp [hi,h,show (T i ω).toReal ∉ Icc (0:ℝ) (t:ℝ) from fun k => h (hI.mp k),
              Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Icc]
        · have h : ¬T i ω ≤ (t:ℝ≥0∞) := fun h => hi (h.trans_lt ENNReal.coe_lt_top)
          simp [hi,h]
      · intro i _
        split <;> simp [hd0]
    exact (Bridges.m4PaymentInverseStieltjes A hMon hRight (μ ω) hμ0 hμC).trans
      (Bridges.m4PaymentInverseStieltjes A hMon hRight (ν ω) hν0 hνC).symm
  refine ⟨⟨hD,hM,?_,?_⟩,he⟩
  · intro ω t
    rw [hR t ω]
    have H (i : Fin n) : (if T i ω ≤ (t:ℝ≥0∞) then d i ω else 0) =
        (if T i ω < (t:ℝ≥0∞) then d i ω else 0) +
        (if T i ω = (t:ℝ≥0∞) then d i ω else 0) := by
      rcases lt_trichotomy (T i ω) (t:ℝ≥0∞) with h | h | h
      · simp [h,h.le,h.ne]
      · simp [h]
      · simp [h.not_ge,h.not_gt,h.ne']
    simp_rw [H,Finset.sum_add_distrib]
    change (∑ i, if T i ω < (t:ℝ≥0∞) then d i ω else 0) +
      (∑ i, if T i ω = (t:ℝ≥0∞) then d i ω else 0) -
      (∑ i, if T i ω < (t:ℝ≥0∞) then d i ω else 0) ≤ _
    rw [add_sub_cancel_left]
    exact hFund t ω
  · intro ω
    let N : Set ℝ := {s | 0 ≤ s ∧ riskProcess L x D s.toNNReal ω < 0}
    have hN : MeasurableSet N := by
      have hh : Measurable (fun s : ℝ => riskProcess L x D s.toNNReal ω) :=
        (((measurable_const.add ((chat04_levy_joint_time_state_measurable L).comp
          (measurable_id.prodMk measurable_const))).sub
          (hM.comp (measurable_id.prodMk measurable_const)))).comp measurable_real_toNNReal
      exact measurableSet_Ici.inter (measurableSet_lt hh measurable_const)
    have hμN : μ ω N = dividendMeasure D ω N := by
      change (_ : Measure ℝ).restrict (Ici (0:ℝ)) N = _
      rw [Measure.restrict_apply hN,inter_eq_left.mpr (fun _ h => h.1)]
    rw [←hμN,he ω]
    dsimp only [ν]
    rw [Measure.sum_apply _ hN]
    rw [tsum_fintype]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : T i ω < ⊤
    · by_cases hiN : (T i ω).toReal ∈ N
      · let t := (T i ω).toNNReal
        have ht : (t:ℝ≥0∞) = T i ω := ENNReal.coe_toNNReal hi.ne
        have hR : x+L.X t ω-D t ω < 0 := by
          simpa only [riskProcess,ENNReal.toNNReal_toReal_eq,t] using hiN.2
        have hX := hFund t ω
        change (∑ j, if T j ω = (t:ℝ≥0∞) then d j ω else 0) ≤ max 0 (x+L.X t ω-D t ω) at hX
        rw [max_eq_left hR.le] at hX
        have hi0 : d i ω = 0 := by
          refine le_antisymm (?_ : d i ω ≤ 0) (hd0 i ω)
          apply le_trans _ hX
          have H := Finset.single_le_sum (f := fun j : Fin n => if T j ω = (t:ℝ≥0∞) then d j ω else 0)
            (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => by split <;> simp [hd0]) (Finset.mem_univ i)
          simpa [ht] using H
        simp [hi,hi0]
      · simp [hi,hiN,Measure.smul_apply,Measure.dirac_apply' _ hN]
    · simp [hi]
