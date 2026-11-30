-- Prove2me | solution 1 for PrescAnalytics.KNN.qRad_tIdx_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:13:16.38017+00:00
-- url     : https://prove2.me/submissions/0955fa4b-177d-4099-8ca5-9cf7645ef349

import Mathlib
import Definitions.hex_3c.hex_aa.Def_PrescAnalytics_KNN_WalkBlocks

set_option linter.unusedSectionVars false
namespace PrescAnalytics.KNN.Aux_qRad

open MeasureTheory Filter Topology Set

variable {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
  (x : EuclideanSpace ℝ (Fin d)) (p : ℝ)

theorem set_nonempty (hp1 : p < 1) :
    {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal p ≤ ν (Metric.closedBall x r)}.Nonempty := by
  have hmono : Monotone (fun n : ℕ => Metric.closedBall x (n : ℝ)) := fun a b hab =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast hab)
  have ht := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [Metric.iUnion_closedBall_nat, measure_univ] at ht
  have hlt : ENNReal.ofReal p < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hp1
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).1 _ hlt).exists
  exact ⟨n, Nat.cast_nonneg n, hn.le⟩

theorem bdd : BddBelow {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal p ≤ ν (Metric.closedBall x r)} :=
  ⟨0, fun _ hr => hr.1⟩

theorem qRad_nonneg (hp1 : p < 1) : 0 ≤ qRad ν x p :=
  le_csInf (set_nonempty ν x p hp1) fun _ hr => hr.1

theorem qRad_le (s : ℝ) (hs : 0 ≤ s) (h : ENNReal.ofReal p ≤ ν (Metric.closedBall x s)) :
    qRad ν x p ≤ s :=
  csInf_le (bdd ν x p) ⟨hs, h⟩

theorem closedBall_ge (hp1 : p < 1) : ENNReal.ofReal p ≤ ν (Metric.closedBall x (qRad ν x p)) := by
  set q := qRad ν x p
  set s : ℕ → Set _ := fun n => Metric.closedBall x (q + 1 / ((n : ℝ) + 1))
  have hanti : Antitone s := fun a b hab => Metric.closedBall_subset_closedBall (by
    have : (a : ℝ) + 1 ≤ b + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
    have := one_div_le_one_div_of_le (by positivity) this
    linarith)
  have hinter : (⋂ n, s n) = Metric.closedBall x q := by
    ext y; simp only [mem_iInter, Metric.mem_closedBall, s]
    constructor
    · intro h
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [h n]
    · intro h n; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun n => measurableSet_closedBall.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter] at ht
  refine ge_of_tendsto' ht fun n => ?_
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt (set_nonempty ν x p hp1) (lt_add_of_pos_right q hpos)
  exact hr.2.trans (measure_mono (Metric.closedBall_subset_closedBall hrlt.le))

theorem ball_le (hp1 : p < 1) : ν (Metric.ball x (qRad ν x p)) ≤ ENNReal.ofReal p := by
  set q := qRad ν x p
  set s : ℕ → Set _ := fun n => Metric.closedBall x (q - 1 / ((n : ℝ) + 1))
  have hmono : Monotone s := fun a b hab => Metric.closedBall_subset_closedBall (by
    have : (a : ℝ) + 1 ≤ b + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
    have := one_div_le_one_div_of_le (by positivity) this
    linarith)
  have hunion : (⋃ n, s n) = Metric.ball x q := by
    ext y; simp only [mem_iUnion, Metric.mem_closedBall, Metric.mem_ball, s]
    constructor
    · rintro ⟨n, hn⟩; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      exact ⟨n, by linarith⟩
  have ht := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hunion] at ht
  refine le_of_tendsto' ht fun n => ?_
  simp only [Function.comp, s]
  by_cases hneg : q - 1 / ((n : ℝ) + 1) < 0
  · rw [Metric.closedBall_eq_empty.2 hneg, measure_empty]; exact bot_le
  · push Not at hneg
    by_contra hc
    push Not at hc
    have := qRad_le ν x p _ hneg hc.le
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

theorem closedBall_eq (r : ℝ) :
    (ν (Metric.closedBall x r)).toReal = (ν (Metric.ball x r)).toReal + (ν (Metric.sphere x r)).toReal := by
  rw [← Metric.ball_union_sphere, measure_union Metric.sphere_disjoint_ball.symm
    Metric.isClosed_sphere.measurableSet, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

end PrescAnalytics.KNN.Aux_qRad

open MeasureTheory ProbabilityTheory Filter Topology
open PrescAnalytics.KNN

theorem solution {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ν] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Measurable (fun x => qRad ν x p) ∧ ∀ n : ℕ, Measurable (fun x => tIdx ν x p n) := by
  -- measurability of x ↦ ν (closedBall x s)
  have hcb : ∀ s : ℝ, Measurable (fun x : EuclideanSpace ℝ (Fin d) => ν (Metric.closedBall x s)) := by
    intro s
    have hS : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist q.2 q.1 ≤ s} :=
      (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
    exact measurable_measure_prodMk_left hS
  have hq : Measurable (fun x => qRad ν x p) := by
    refine measurable_of_Iic fun s => ?_
    by_cases hs : 0 ≤ s
    · have : (fun x => qRad ν x p) ⁻¹' Set.Iic s =
          {x | ENNReal.ofReal p ≤ ν (Metric.closedBall x s)} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq]
        constructor
        · intro h
          exact (Aux_qRad.closedBall_ge ν x p hp1).trans
            (measure_mono (Metric.closedBall_subset_closedBall h))
        · exact Aux_qRad.qRad_le ν x p s hs
      rw [this]
      exact measurableSet_le measurable_const (hcb s)
    · have : (fun x => qRad ν x p) ⁻¹' Set.Iic s = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le (not_le.1 hs) (Aux_qRad.qRad_nonneg ν x p hp1)
      rw [this]; exact MeasurableSet.empty
  have hjoint : ∀ (R : ℝ → ℝ → Prop), IsClosed {q : ℝ × ℝ | R q.1 q.2} →
      Measurable (fun x : EuclideanSpace ℝ (Fin d) => ν {y | R (dist y x) (qRad ν x p)}) := by
    intro R hR
    let S : Set ((EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) :=
      (fun q => (dist q.2 q.1.1, q.1.2)) ⁻¹' {q : ℝ × ℝ | R q.1 q.2}
    have hc : Continuous (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) =>
        (dist q.2 q.1.1, q.1.2)) := by fun_prop
    have hS : MeasurableSet S := (hR.preimage hc).measurableSet
    have h2 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ => ν (Prod.mk q ⁻¹' S)) :=
      measurable_measure_prodMk_left hS
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) => (x, qRad ν x p)) :=
      measurable_id.prodMk hq
    have h3 := h2.comp hm
    have e : ((fun q : EuclideanSpace ℝ (Fin d) × ℝ => ν (Prod.mk q ⁻¹' S)) ∘
        (fun x : EuclideanSpace ℝ (Fin d) => (x, qRad ν x p))) =
        fun x => ν {y | R (dist y x) (qRad ν x p)} := by
      funext x
      simp only [Function.comp_apply]
      congr 1
    rw [e] at h3
    exact h3
  have hcl : Measurable (fun x : EuclideanSpace ℝ (Fin d) => ν (Metric.closedBall x (qRad ν x p))) :=
    hjoint (fun a b => a ≤ b) (isClosed_le continuous_fst continuous_snd)
  have hsph : Measurable (fun x : EuclideanSpace ℝ (Fin d) => ν (Metric.sphere x (qRad ν x p))) :=
    hjoint (fun a b => a = b) (isClosed_eq continuous_fst continuous_snd)
  have hball : Measurable (fun x : EuclideanSpace ℝ (Fin d) =>
      (ν (Metric.ball x (qRad ν x p))).toReal) := by
    have : (fun x : EuclideanSpace ℝ (Fin d) => (ν (Metric.ball x (qRad ν x p))).toReal) =
        fun x => (ν (Metric.closedBall x (qRad ν x p))).toReal -
          (ν (Metric.sphere x (qRad ν x p))).toReal := by
      funext x; rw [Aux_qRad.closedBall_eq ν x]; ring
    rw [this]; exact hcl.ennreal_toReal.sub hsph.ennreal_toReal
  refine ⟨hq, fun n => ?_⟩
  unfold tIdx
  exact ((measurable_const.mul (measurable_const.sub hball)).div
    hsph.ennreal_toReal).nat_ceil
