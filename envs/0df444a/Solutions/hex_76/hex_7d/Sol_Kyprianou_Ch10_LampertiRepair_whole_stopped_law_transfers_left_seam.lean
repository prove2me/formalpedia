-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.whole_stopped_law_transfers_left_seam
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:20:29.130455+00:00
-- url     : https://prove2.me/submissions/6e61d950-1aff-4d28-8995-e2d707febcad

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

private theorem measurable_rational_left_seam_test {E : Type*} [MeasurableSpace E]
    (a : E → ℝ≥0) (v : E → ℝ) (f : ℚ → E → ℝ)
    (ha : Measurable a) (hv : Measurable v) (hf : ∀ q, Measurable (f q)) :
    MeasurableSet {w | ∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ,
      (a w : ℝ) - 1 / ((m : ℝ)+1) < (Real.toNNReal (q : ℝ) : ℝ) →
      Real.toNNReal (q : ℝ) < a w →
      dist (f q w) (v w) ≤ 1 / ((n : ℝ)+1)} := by
  let S (n m : ℕ) (q : ℚ) := {w : E |
    (a w : ℝ) - 1 / ((m : ℝ)+1) < (Real.toNNReal (q : ℝ) : ℝ) →
    Real.toNNReal (q : ℝ) < a w →
    dist (f q w) (v w) ≤ 1 / ((n : ℝ)+1)}
  rw [show {w : E | _} = ⋂ n : ℕ, ⋃ m : ℕ, ⋂ q : ℚ, S n m q from by
    ext w; simp [S]]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro m
  apply MeasurableSet.iInter
  intro q
  let J := {w : E | (a w : ℝ) - 1 / ((m : ℝ)+1) < (Real.toNNReal (q : ℝ) : ℝ)}
  let K := {w : E | Real.toNNReal (q : ℝ) < a w}
  let H := {w : E | dist (f q w) (v w) ≤ 1 / ((n : ℝ)+1)}
  have hJ : MeasurableSet J :=
    measurableSet_lt ((NNReal.continuous_coe.measurable.comp ha).sub_const _) measurable_const
  have hK : MeasurableSet K := measurableSet_lt measurable_const ha
  have hH : MeasurableSet H := measurableSet_le ((continuous_fst.dist continuous_snd).measurable.comp ((hf q).prodMk hv)) measurable_const
  have he : S n m q = Jᶜ ∪ Kᶜ ∪ H := by
    ext w
    change ((w ∈ J → w ∈ K → w ∈ H) ↔ w ∈ Jᶜ ∪ Kᶜ ∪ H)
    simp only [mem_union,mem_compl_iff]
    tauto
  rw [he]
  exact (hJ.compl.union hK.compl).union hH
private theorem rational_left_seam_limit (f : ℝ≥0 → ℝ) (a : ℝ≥0) (v : ℝ)
    (hRight : ∀ t < a, ContinuousWithinAt f (Ici t) t) :
    (∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ,
      (a : ℝ) - 1 / ((m : ℝ)+1) < (Real.toNNReal (q : ℝ) : ℝ) →
      Real.toNNReal (q : ℝ) < a →
      dist (f (Real.toNNReal (q : ℝ))) v ≤ 1 / ((n : ℝ)+1)) ↔
    Tendsto f (𝓝[<] a) (𝓝 v) := by
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    obtain ⟨m,hm⟩ := h n
    have hd : 0 < (1 : ℝ) / ((m : ℝ)+1) := by positivity
    have hNearL : ∀ᶠ t : ℝ≥0 in 𝓝[<] a,
        (a : ℝ) - 1 / ((m : ℝ)+1) < (t : ℝ) :=
      nhdsWithin_le_nhds (NNReal.continuous_coe.continuousAt.eventually
        (lt_mem_nhds (sub_lt_self _ hd)))
    have hNear := hNearL.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ≥0 in 𝓝[<] a, t ∈ Iio a)
    filter_upwards [hNear] with t ht
    suffices hB : dist (f t) v ≤ 1 / ((n : ℝ)+1) from hB.trans_lt hn
    by_contra! hBad
    have haN : ∀ᶠ u : ℝ≥0 in 𝓝[≥] t, u < a :=
      nhdsWithin_le_nhds (gt_mem_nhds ht.2)
    have hc : ContinuousWithinAt (fun u => dist (f u) v) (Ici t) t :=
      (hRight t ht.2).dist continuousWithinAt_const
    have hB : ∀ᶠ u : ℝ≥0 in 𝓝[≥] t, 1 / ((n : ℝ)+1) < dist (f u) v :=
      hc.eventually (lt_mem_nhds hBad)
    obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhdsWithin_iff.mp (haN.and hB)
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ)+δ by linarith)
    let r := Real.toNNReal (q : ℝ)
    have hr : (r : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (t.coe_nonneg.trans hq.le)
    have htr : t ≤ r := NNReal.coe_le_coe.mp (by rw [hr]; exact hq.le)
    have hDist : r ∈ Metric.ball t δ := by
      rw [Metric.mem_ball,NNReal.dist_eq,hr,abs_of_nonneg (sub_nonneg.mpr hq.le)]
      linarith
    obtain ⟨hra,hrbad⟩ := hBall ⟨hDist,htr⟩
    exact hrbad.not_ge (hm q (ht.1.trans_le (NNReal.coe_le_coe.mpr htr)) hra)
  · intro h n
    have hn : 0 < (1 : ℝ) / ((n : ℝ)+1) := by positivity
    have H := (Metric.tendsto_nhds.mp h _ hn)
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp H
    have hl := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    obtain ⟨m,hm⟩ := (hl.eventually (gt_mem_nhds hδ)).exists
    refine ⟨m,fun q hq hqa => le_of_lt (hd ⟨?_,hqa⟩)⟩
    rw [Metric.mem_ball,NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hqa.le))]
    linarith

theorem solution {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (R : Measure D)
    (F : Ω → ℝ≥0 → ℝ × ℝ) (G : D → ℝ≥0 → ℝ × ℝ)
    (hF : AEMeasurable F P) (hG : AEMeasurable G R)
    (hLaw : P.map F = R.map G)
    (a : (ℝ≥0 → ℝ × ℝ) → ℝ≥0) (v : (ℝ≥0 → ℝ × ℝ) → ℝ)
    (ha : Measurable a) (hv : Measurable v)
    (B : Set (ℝ≥0 → ℝ × ℝ)) (hB : MeasurableSet B)
    (hRef : ∀ᵐ w ∂R, G w ∈ B → Tendsto (fun t => (G w t).1) (𝓝[<] (a (G w))) (𝓝 (v (G w))))
    (hRefRight : ∀ᵐ w ∂R, ∀ t < a (G w),
      ContinuousWithinAt (fun s => (G w s).1) (Ici t) t)
    (hSrcRight : ∀ᵐ w ∂P, ∀ t < a (F w),
      ContinuousWithinAt (fun s => (F w s).1) (Ici t) t) :
    ∀ᵐ w ∂P, F w ∈ B → Tendsto (fun t => (F w t).1) (𝓝[<] (a (F w))) (𝓝 (v (F w))) := by
  let Test (p : ℝ≥0 → ℝ × ℝ) := ∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ,
    (a p : ℝ) - 1 / ((m : ℝ)+1) < (Real.toNNReal (q : ℝ) : ℝ) →
    Real.toNNReal (q : ℝ) < a p →
    dist (p (Real.toNNReal (q : ℝ))).1 (v p) ≤ 1 / ((n : ℝ)+1)
  have hTest : MeasurableSet {p | Test p} :=
    measurable_rational_left_seam_test a v (fun q p => (p (Real.toNNReal (q : ℝ))).1) ha hv
      (fun q => measurable_fst.comp (measurable_pi_apply _))
  have hMeas : MeasurableSet {p | p ∈ B → Test p} := by
    rw [show {p | p ∈ B → Test p} = Bᶜ ∪ {p | Test p} from by
      ext p; simp [imp_iff_not_or]]
    exact hB.compl.union hTest
  have hRaw : ∀ᵐ w ∂R, G w ∈ B → Test (G w) := by
    filter_upwards [hRef,hRefRight] with w hw hr hBW
    exact (rational_left_seam_limit (fun t => (G w t).1) (a (G w)) (v (G w)) hr).mpr (hw hBW)
  have hSrc : ∀ᵐ w ∂P, F w ∈ B → Test (F w) := by
    apply ae_of_ae_map (p := fun p => p ∈ B → Test p) hF
    rw [hLaw]
    exact (ae_map_iff hG hMeas).mpr hRaw
  filter_upwards [hSrc,hSrcRight] with w hw hr hBW
  exact (rational_left_seam_limit (fun t => (F w t).1) (a (F w)) (v (F w)) hr).mp (hw hBW)
