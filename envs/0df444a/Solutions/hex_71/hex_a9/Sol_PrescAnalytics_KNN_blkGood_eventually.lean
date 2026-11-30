-- Prove2me | solution 1 for PrescAnalytics.KNN.blkGood_eventually
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:49:55.954904+00:00
-- url     : https://prove2.me/submissions/5f9823b6-37e4-47e9-a61b-940ec34a1bfb

import Mathlib
import Definitions.hex_3c.hex_aa.Def_PrescAnalytics_KNN_WalkBlocks
import Theorems.hex_c6.hex_f4.Thm_PrescAnalytics_KNN_blk_asymptotics
import Theorems.hex_9e.hex_e4.Thm_PrescAnalytics_KNN_qRad_tIdx_props
import Theorems.hex_97.hex_a7.Thm_PrescAnalytics_KNN_chebyshev_indep_sum

open MeasureTheory ProbabilityTheory Filter Topology

namespace PrescAnalytics.KNN.Aux_G4

open Classical

theorem measurableSet_inBlk {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) (C δ α ε : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (j i : ℕ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) |
      InBlk μ C δ α ε x j p.1 i} := by
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) =>
      dist x p.1) := measurable_const.dist measurable_fst
  have : {p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) | InBlk μ C δ α ε x j p.1 i}
      = {p | dist x p.1 < blkRad μ C δ α ε x j} ∪
        ({p | dist x p.1 = blkRad μ C δ α ε x j} ∩ {_p | i < blkT μ C δ α ε x j}) := by
    ext p; simp [InBlk, InLex]
  rw [this]
  exact (measurableSet_lt hm measurable_const).union
    ((measurableSet_eq_fun hm measurable_const).inter (MeasurableSet.const _))

theorem integrable_of_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : X → ℝ} (hF : Measurable F) (M : ℝ) (hb : ∀ p, |F p| ≤ M) : Integrable F μ :=
  Integrable.mono' (integrable_const M) hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb p)

theorem measure_inBlk {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) (C δ α ε : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (j i : ℕ) :
    μ {p | InBlk μ C δ α ε x j p.1 i} =
      if i < blkT μ C δ α ε x j then (μ.map Prod.fst) (Metric.closedBall x (blkRad μ C δ α ε x j))
      else (μ.map Prod.fst) (Metric.ball x (blkRad μ C δ α ε x j)) := by
  split_ifs with h
  · rw [Measure.map_apply measurable_fst Metric.isClosed_closedBall.measurableSet]
    congr 1; ext p
    simp [InBlk, InLex, Metric.mem_closedBall, dist_comm, h, le_iff_lt_or_eq]
  · rw [Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet]
    congr 1; ext p
    simp [InBlk, InLex, Metric.mem_ball, dist_comm, h]

theorem sum_mass (n t : ℕ) (htn : t ≤ n) (cb b : ℝ) :
    ∑ i ∈ Finset.range n, (if i < t then cb else b) = t * cb + ((n - t : ℕ) : ℝ) * b := by
  rw [← Finset.sum_range_add_sum_Ico _ htn,
    Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.1 hi)),
    Finset.sum_congr rfl (fun i hi => if_neg (not_lt.2 (Finset.mem_Ico.1 hi).1))]
  simp


theorem closedBall_toReal {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (ν (Metric.closedBall x r)).toReal = (ν (Metric.ball x r)).toReal + (ν (Metric.sphere x r)).toReal := by
  rw [← Metric.ball_union_sphere, measure_union _ Metric.isClosed_sphere.measurableSet,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [Set.disjoint_left]
  intro p hp hq
  rw [Metric.mem_ball] at hp; rw [Metric.mem_sphere] at hq; linarith

theorem integral_S {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)))
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS_meas : ∀ i, Measurable (S i)) (hS_law : ∀ i, P.map (S i) = μ) (i : ℕ)
    (F : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ) (hF : Measurable F) :
    ∫ ω, F (S i ω) ∂P = ∫ p, F p ∂μ := by
  rw [← hS_law i, integral_map (hS_meas i).aemeasurable hF.aestronglyMeasurable]

theorem key_j
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS_meas : ∀ i, Measurable (S i)) (hS_indep : iIndepFun S P)
    (hS_law : ∀ i, P.map (S i) = μ)
    (C δ α ε : ℝ) (hε : 0 < ε)
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : Integrable (fun p => g p.2) μ) (x : EuclideanSpace ℝ (Fin dx)) (j : ℕ)
    (hK : 1 ≤ ε * blkK C δ α j)
    (htn : blkT μ C δ α ε x j ≤ blk α j)
    (hlow : (1 + ε) * (blkK C δ α j : ℝ) ≤ (blk α j : ℝ) *
        ((μ.map Prod.fst) (Metric.ball x (blkRad μ C δ α ε x j))).toReal +
        (blkT μ C δ α ε x j : ℝ) * ((μ.map Prod.fst) (Metric.sphere x (blkRad μ C δ α ε x j))).toReal)
    (hupp : (blk α j : ℝ) *
        ((μ.map Prod.fst) (Metric.ball x (blkRad μ C δ α ε x j))).toReal +
        (blkT μ C δ α ε x j : ℝ) * ((μ.map Prod.fst) (Metric.sphere x (blkRad μ C δ α ε x j))).toReal
        ≤ (1 + ε) * (blkK C δ α j : ℝ) + 1) :
    P {ω | ¬ BlkGood μ S g C δ α ε x j ω} ≤
      ENNReal.ofReal (((1 + ε) * blkK C δ α j + 1) / (ε * blkK C δ α j) ^ 2) +
      ENNReal.ofReal (blkBad μ g C δ α ε x j) + ENNReal.ofReal (blkBad μ g C δ α ε x j) := by
  set K : ℝ := (blkK C δ α j : ℝ) with hKdef
  set n := blk α j with hn
  set n' := blk α (j + 1) with hn'
  have hKpos : 0 < K := by
    by_contra hc; push Not at hc; nlinarith
  have hεK : 0 < ε * K := mul_pos hε hKpos
  set f : ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ :=
    fun i p => if InBlk μ C δ α ε x j p.1 i then 1 else 0 with hf
  set h : ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ :=
    fun i p => if InBlk μ C δ α ε x j p.1 i then (if g p.2 ≤ K then g p.2 else 0) else 0 with hh
  have hf_meas : ∀ i, Measurable (f i) := fun i =>
    Measurable.ite (measurableSet_inBlk μ C δ α ε x j i) measurable_const measurable_const
  have hh_meas : ∀ i, Measurable (h i) := fun i =>
    Measurable.ite (measurableSet_inBlk μ C δ α ε x j i)
      (Measurable.ite (measurableSet_le (hg_meas.comp measurable_snd) measurable_const)
        (hg_meas.comp measurable_snd) measurable_const) measurable_const
  have hf_bdd : ∀ i p, |f i p| ≤ 1 := fun i p => by simp only [hf]; split_ifs <;> simp
  have hh_bdd : ∀ i p, |h i p| ≤ K := fun i p => by
    simp only [hh]; split_ifs with h1 h2
    · rw [abs_of_nonneg (hg_nn _)]; exact h2
    · simp; exact hKpos.le
    · simp; exact hKpos.le
  -- the three events
  set A := {ω | ε * K ≤ |∑ i ∈ Finset.range n, (f i (S i ω) - ∫ ω', f i (S i ω') ∂P)|} with hA
  set G := {ω | ε * K ≤ |∑ i ∈ Finset.range n', (h i (S i ω) - ∫ ω', h i (S i ω') ∂P)|} with hG
  set Bs : ℕ → Set (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) :=
    fun i => {p | InBlk μ C δ α ε x j p.1 i ∧ K < g p.2} with hBs
  have hBs_meas : ∀ i, MeasurableSet (Bs i) := fun i =>
    (measurableSet_inBlk μ C δ α ε x j i).inter
      (measurableSet_lt measurable_const (hg_meas.comp measurable_snd))
  set B := ⋃ i ∈ Finset.range n', S i ⁻¹' Bs i with hB
  set tm : ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ :=
    fun i p => if InBlk μ C δ α ε x j p.1 i then
        ((if K < g p.2 then 1 else 0) + (if g p.2 ≤ K then g p.2 ^ 2 else 0) / (ε * K) ^ 2)
      else 0 with htm
  have hbad : blkBad μ g C δ α ε x j = ∑ i ∈ Finset.range n', ∫ p, tm i p ∂μ := rfl
  have htm_nn : ∀ i p, 0 ≤ tm i p := fun i p => by
    simp only [htm]; split_ifs <;> positivity
  have htm_bdd : ∀ i p, |tm i p| ≤ 1 + K ^ 2 / (ε * K) ^ 2 := fun i p => by
    rw [abs_of_nonneg (htm_nn i p)]
    simp only [htm]
    have hK2 : 0 ≤ K ^ 2 / (ε * K) ^ 2 := by positivity
    split_ifs with h1 h2 h3 h3
    · exfalso; linarith
    · rw [zero_div, add_zero]; linarith
    · have : g p.2 ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (hg_nn _) h3 2
      have : g p.2 ^ 2 / (ε * K) ^ 2 ≤ K ^ 2 / (ε * K) ^ 2 := by gcongr
      linarith
    · exfalso; linarith [not_lt.1 h2, not_le.1 h3]
    · positivity
  have htm_meas : ∀ i, Measurable (tm i) := fun i =>
    Measurable.ite (measurableSet_inBlk μ C δ α ε x j i)
      ((Measurable.ite (measurableSet_lt measurable_const (hg_meas.comp measurable_snd))
        measurable_const measurable_const).add
        ((Measurable.ite (measurableSet_le (hg_meas.comp measurable_snd) measurable_const)
          ((hg_meas.comp measurable_snd).pow_const 2) measurable_const).div_const _))
      measurable_const
  have htm_int : ∀ i, Integrable (tm i) μ := fun i => integrable_of_bdd (htm_meas i) _ (htm_bdd i)
  have hbad_nn : ∀ i, 0 ≤ ∫ p, tm i p ∂μ := fun i => integral_nonneg (htm_nn i)
  -- expected count
  have hEf : ∀ i, ∫ ω, f i (S i ω) ∂P =
      if i < blkT μ C δ α ε x j then
        ((μ.map Prod.fst) (Metric.closedBall x (blkRad μ C δ α ε x j))).toReal
      else ((μ.map Prod.fst) (Metric.ball x (blkRad μ C δ α ε x j))).toReal := by
    intro i
    rw [integral_S μ S hS_meas hS_law i _ (hf_meas i)]
    have : f i = Set.indicator {p | InBlk μ C δ α ε x j p.1 i} 1 := by
      ext p; simp only [hf, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    rw [this, integral_indicator_one (measurableSet_inBlk μ C δ α ε x j i), measureReal_def,
      measure_inBlk]
    split_ifs <;> rfl
  have hEcnt : ∑ i ∈ Finset.range n, ∫ ω, f i (S i ω) ∂P =
      (n : ℝ) * ((μ.map Prod.fst) (Metric.ball x (blkRad μ C δ α ε x j))).toReal +
      (blkT μ C δ α ε x j : ℝ) *
        ((μ.map Prod.fst) (Metric.sphere x (blkRad μ C δ α ε x j))).toReal := by
    rw [Finset.sum_congr rfl (fun i _ => hEf i), sum_mass n _ htn, closedBall_toReal,
      Nat.cast_sub htn]
    ring
  have hEcnt2 : ∑ i ∈ Finset.range n, ∫ ω, (f i (S i ω)) ^ 2 ∂P =
      ∑ i ∈ Finset.range n, ∫ ω, f i (S i ω) ∂P := by
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [hf]; split_ifs <;> simp
  -- bound on P A
  have hPA : P A ≤ ENNReal.ofReal (((1 + ε) * K + 1) / (ε * K) ^ 2) := by
    refine (chebyshev_indep_sum S hS_meas hS_indep f hf_meas 1 hf_bdd n (ε * K) hεK).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [hEcnt2, hEcnt]
    gcongr
  -- bound on P B
  have hPB : P B ≤ ENNReal.ofReal (blkBad μ g C δ α ε x j) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [hbad, ENNReal.ofReal_sum_of_nonneg (fun i _ => hbad_nn i)]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : P (S i ⁻¹' Bs i) = μ (Bs i) := by
      rw [← hS_law i, Measure.map_apply (hS_meas i) (hBs_meas i)]
    rw [h1, ← ENNReal.ofReal_toReal (measure_ne_top μ (Bs i))]
    apply ENNReal.ofReal_le_ofReal
    rw [← measureReal_def, ← integral_indicator_one (hBs_meas i)]
    refine integral_mono ((integrable_const 1).indicator (hBs_meas i)) (htm_int i) fun p => ?_
    by_cases hp : p ∈ Bs i
    · rw [Set.indicator_of_mem hp]
      obtain ⟨hp1, hp2⟩ := hp
      simp only [htm, if_pos hp1, if_pos hp2, if_neg (not_le.2 hp2)]
      simp
    · rw [Set.indicator_of_notMem hp]; exact htm_nn i p
  -- bound on P G
  have hPG : P G ≤ ENNReal.ofReal (blkBad μ g C δ α ε x j) := by
    refine (chebyshev_indep_sum S hS_meas hS_indep h hh_meas K hh_bdd n' (ε * K) hεK).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [hbad, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_S μ S hS_meas hS_law i (fun p => (h i p) ^ 2) ((hh_meas i).pow_const 2),
      ← integral_div]
    refine integral_mono (integrable_of_bdd (((hh_meas i).pow_const 2).div_const _)
        (K ^ 2 / (ε * K) ^ 2) fun p => ?_) (htm_int i) fun p => ?_
    · rw [abs_of_nonneg (by positivity)]
      have : (h i p) ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hh_bdd i p) 2
      exact div_le_div_of_nonneg_right this (by positivity)
    · simp only [hh, htm]
      split_ifs with h1 h2 h3 <;> first | (exfalso; linarith) | simp
  have hsub : {ω | ¬ BlkGood μ S g C δ α ε x j ω} ⊆ A ∪ B ∪ G := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    obtain ⟨⟨hnA, hnB⟩, hnG⟩ := hc
    apply hω
    have hB' : ∀ i < n', InBlk μ C δ α ε x j (S i ω).1 i → g (S i ω).2 ≤ K := by
      intro i hi hin
      by_contra hlt; push Not at hlt
      exact hnB (Set.mem_biUnion (Finset.mem_range.2 hi) ⟨hin, hlt⟩)
    refine ⟨?_, hB', ?_⟩
    · have hcnt : ((((Finset.range n).filter fun i =>
          InBlk μ C δ α ε x j (S i ω).1 i).card : ℕ) : ℝ) = ∑ i ∈ Finset.range n, f i (S i ω) := by
        rw [Finset.natCast_card_filter]
      have hA' : ¬ (ε * K ≤ |∑ i ∈ Finset.range n, (f i (S i ω) - ∫ ω', f i (S i ω') ∂P)|) := hnA
      rw [not_le, Finset.sum_sub_distrib, hEcnt] at hA'
      have := (abs_lt.1 hA').1
      have hK_le : K ≤ ((((Finset.range n).filter fun i =>
          InBlk μ C δ α ε x j (S i ω).1 i).card : ℕ) : ℝ) := by rw [hcnt]; linarith
      rw [hKdef] at hK_le
      exact_mod_cast hK_le
    · have hsumeq : ∑ i ∈ Finset.range n', (if InBlk μ C δ α ε x j (S i ω).1 i then g (S i ω).2 else 0)
          = ∑ i ∈ Finset.range n', h i (S i ω) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [hh]
        split_ifs with h1 h2
        · rfl
        · exact absurd (hB' i (Finset.mem_range.1 hi) h1) h2
        · rfl
      have hG' : ¬ (ε * K ≤ |∑ i ∈ Finset.range n', (h i (S i ω) - ∫ ω', h i (S i ω') ∂P)|) := hnG
      rw [not_le, Finset.sum_sub_distrib] at hG'
      have hG2 := (abs_lt.1 hG').2
      have hEh : ∑ i ∈ Finset.range n', ∫ ω', h i (S i ω') ∂P ≤ blkMean μ g C δ α ε x j := by
        unfold blkMean
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_S μ S hS_meas hS_law i _ (hh_meas i)]
        have hite_meas : Measurable (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) =>
            if InBlk μ C δ α ε x j p.1 i then g p.2 else 0) :=
          Measurable.ite (measurableSet_inBlk μ C δ α ε x j i) (hg_meas.comp measurable_snd)
            measurable_const
        refine integral_mono (integrable_of_bdd (hh_meas i) K (hh_bdd i))
          (Integrable.mono' hg_int hite_meas.aestronglyMeasurable
            (Filter.Eventually.of_forall fun p => ?_)) fun p => ?_
        · rw [Real.norm_eq_abs]; split_ifs
          · rw [abs_of_nonneg (hg_nn _)]
          · simp [hg_nn]
        · simp only [hh]; split_ifs <;> first | exact le_rfl | exact hg_nn _
      rw [hsumeq]; linarith
  calc P {ω | ¬ BlkGood μ S g C δ α ε x j ω} ≤ P (A ∪ B ∪ G) := measure_mono hsub
    _ ≤ P A + P B + P G :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ _ := by gcongr

end PrescAnalytics.KNN.Aux_G4

open PrescAnalytics.KNN PrescAnalytics.KNN.Aux_G4

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS_meas : ∀ i, Measurable (S i)) (hS_indep : iIndepFun S P)
    (hS_law : ∀ i, P.map (S i) = μ)
    (C δ α ε : ℝ) (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 1 < α) (hε : 0 < ε)
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : Integrable (fun p => g p.2) μ) (x : EuclideanSpace ℝ (Fin dx))
    (hsum : Summable (fun j => blkBad μ g C δ α ε x j)) :
    ∀ᵐ ω ∂P, ∀ᶠ j in atTop, BlkGood μ S g C δ α ε x j ω := by
  have : IsProbabilityMeasure (μ.map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  obtain ⟨hn1, -, -, -, -, hev, hmass, ⟨c, hc, hcv⟩⟩ := blk_asymptotics C δ α ε hC hδ0 hδ1 hα hε
  have hev2 : ∀ᶠ j in atTop, 1 ≤ ε * (blkK C δ α j : ℝ) ∧ blkMass C δ α ε j < 1 := by
    filter_upwards [hev, (tendsto_order.1 hmass).2 1 one_pos] with j hj h1 using ⟨hj.2.2.1, h1⟩
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 hev2
  set M : ℝ := (1 + 2 * ε) / ε ^ 2 with hM
  set u : ℕ → ENNReal := fun j =>
    ENNReal.ofReal (if (1 : ℝ) ≤ (blkK C δ α j : ℝ) then 1 / (blkK C δ α j : ℝ) else 0) with hu
  have hbad_nn : ∀ j, 0 ≤ blkBad μ g C δ α ε x j := by
    intro j; unfold blkBad
    refine Finset.sum_nonneg fun i _ => integral_nonneg fun p => ?_
    simp only
    split_ifs <;> positivity
  have key : ∀ j, J0 ≤ j → P {ω | ¬ BlkGood μ S g C δ α ε x j ω} ≤
      ENNReal.ofReal M * u j + (ENNReal.ofReal (blkBad μ g C δ α ε x j) +
        ENNReal.ofReal (blkBad μ g C δ α ε x j)) := by
    intro j hj
    obtain ⟨hK, hp1⟩ := hJ0 j hj
    have hKpos : 0 < (blkK C δ α j : ℝ) := by
      by_contra h; push Not at h; nlinarith
    have hK1 : (1 : ℝ) ≤ blkK C δ α j := by
      have : 0 < blkK C δ α j := by exact_mod_cast hKpos
      exact_mod_cast this
    have hnpos : (0 : ℝ) < blk α j := by exact_mod_cast hn1 j
    have hp0 : 0 < blkMass C δ α ε j := by unfold blkMass; positivity
    obtain ⟨-, -, -, -, ht⟩ := qRad_tIdx_props (μ.map Prod.fst) x _ hp0 hp1
    obtain ⟨htn, hlo, hup⟩ := ht (blk α j)
    have hnp : (blk α j : ℝ) * blkMass C δ α ε j = (1 + ε) * blkK C δ α j := by
      unfold blkMass; field_simp
    rw [hnp] at hlo hup
    have h1 := key_j μ S hS_meas hS_indep hS_law C δ α ε hε g hg_meas hg_nn hg_int x j hK htn hlo hup
    refine h1.trans ?_
    rw [add_assoc]
    gcongr
    simp only [hu, if_pos hK1]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    set K : ℝ := (blkK C δ α j : ℝ)
    have : ((1 + ε) * K + 1) / (ε * K) ^ 2 ≤ ((1 + 2 * ε) * K) / (ε * K) ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    refine this.trans (le_of_eq ?_)
    rw [hM]; field_simp
  set s : ℕ → Set Ω := fun j => {ω | ¬ BlkGood μ S g C δ α ε x (j + J0) ω} with hs
  have hsum' : Summable (fun j => blkBad μ g C δ α ε x (j + J0)) :=
    hsum.comp_injective (add_left_injective J0)
  have hfin : ∑' j, P (s j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => key (j + J0) (Nat.le_add_left _ _))
    rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left,
      ← ENNReal.ofReal_tsum_of_nonneg (fun j => hbad_nn _) hsum']
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_,
      ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩⟩
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := c / 1))
      ((ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective J0) u).trans ?_)
    exact (hcv 1 one_pos).2
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  obtain ⟨a, ha⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨a + J0, fun b hb => ?_⟩
  have := ha (b - J0) (by omega)
  simp only [hs, Set.mem_ofPred_eq, not_not] at this
  rwa [Nat.sub_add_cancel (by omega)] at this
