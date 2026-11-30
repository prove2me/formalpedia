-- Prove2me | solution 1 for PrescAnalytics.KNN.qRad_tIdx_props
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:51:36.292136+00:00
-- url     : https://prove2.me/submissions/f0e06732-d39a-47db-a652-762be3117764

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

theorem solution {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ qRad ν x p ∧ ENNReal.ofReal p ≤ ν (Metric.closedBall x (qRad ν x p)) ∧
    ν (Metric.ball x (qRad ν x p)) ≤ ENNReal.ofReal p ∧
    (∀ s : ℝ, 0 ≤ s → ENNReal.ofReal p ≤ ν (Metric.closedBall x s) → qRad ν x p ≤ s) ∧
    ∀ n : ℕ, tIdx ν x p n ≤ n ∧
      (n : ℝ) * p ≤ (n : ℝ) * (ν (Metric.ball x (qRad ν x p))).toReal +
        (tIdx ν x p n : ℝ) * (ν (Metric.sphere x (qRad ν x p))).toReal ∧
      (n : ℝ) * (ν (Metric.ball x (qRad ν x p))).toReal +
        (tIdx ν x p n : ℝ) * (ν (Metric.sphere x (qRad ν x p))).toReal ≤ (n : ℝ) * p + 1 := by
  have hcb := Aux_qRad.closedBall_ge ν x p hp1
  have hb := Aux_qRad.ball_le ν x p hp1
  refine ⟨Aux_qRad.qRad_nonneg ν x p hp1, hcb, hb, Aux_qRad.qRad_le ν x p, fun n => ?_⟩
  set q := qRad ν x p
  set a := (ν (Metric.ball x q)).toReal with ha
  set f := (ν (Metric.sphere x q)).toReal with hf
  have hceq := Aux_qRad.closedBall_eq ν x q
  have hap : a ≤ p := ENNReal.toReal_le_of_le_ofReal hp0.le hb
  have hcp : p ≤ a + f := by
    rw [← hceq]; exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hcb
  have hf0 : 0 ≤ f := ENNReal.toReal_nonneg
  have hf1 : f ≤ 1 := by
    rw [hf]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht : tIdx ν x p n = ⌈(n : ℝ) * (p - a) / f⌉₊ := rfl
  rw [ht]
  rcases hf0.eq_or_lt with hfz | hfpos
  · rw [← hfz, div_zero, Nat.ceil_zero]
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_le, true_and]
    have : a = p := le_antisymm hap (by linarith)
    rw [this]; constructor <;> linarith
  · have hy0 : 0 ≤ (n : ℝ) * (p - a) / f := div_nonneg (mul_nonneg hn0 (by linarith)) hfpos.le
    have hyn : (n : ℝ) * (p - a) / f ≤ n := by
      rw [div_le_iff₀ hfpos]; exact mul_le_mul_of_nonneg_left (by linarith) hn0
    have hle := Nat.le_ceil ((n : ℝ) * (p - a) / f)
    have hlt := Nat.ceil_lt_add_one hy0
    refine ⟨Nat.ceil_le.2 hyn, ?_, ?_⟩
    · have : (n : ℝ) * (p - a) ≤ (⌈(n : ℝ) * (p - a) / f⌉₊ : ℝ) * f := by
        rw [← div_le_iff₀ hfpos]; exact hle
      linarith
    · have : (⌈(n : ℝ) * (p - a) / f⌉₊ : ℝ) * f ≤ ((n : ℝ) * (p - a) / f + 1) * f :=
        mul_le_mul_of_nonneg_right hlt.le hf0
      rw [add_mul, div_mul_cancel₀ _ hfpos.ne', one_mul] at this
      linarith
