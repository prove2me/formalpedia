-- Prove2me | solution 1 for InterviewSched.proposition_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:04:57.864227+00:00
-- url     : https://prove2.me/submissions/c6410dca-0895-4184-8e11-2d7c2cc0bf1d

import Mathlib
import Definitions.hex_cd.hex_9f.Def_InterviewSched_AdaptivePolicy

set_option autoImplicit false

open Classical MeasureTheory
open scoped ENNReal

namespace P11Aux
open InterviewSched

lemma half_below (μ : MeasureTheory.ProbabilityMeasure ℝ)
    (hmed : (μ : Measure ℝ) {x | ∫ y, y ∂(μ : Measure ℝ) < x} = 1 / 2)
    (hna : ∀ x, (μ : Measure ℝ) {x} = 0) (c : ℝ) (hc : ∫ y, y ∂(μ : Measure ℝ) = c) :
    (μ : Measure ℝ) (Set.Iio c) ≠ 0 := by
  intro h0
  have h1 : (μ : Measure ℝ) (Set.Iic c) = 0 := by
    rw [← Set.Iio_union_right]
    refine le_antisymm ?_ bot_le
    calc (μ : Measure ℝ) (Set.Iio c ∪ {c}) ≤ (μ : Measure ℝ) (Set.Iio c) + (μ : Measure ℝ) {c} :=
          measure_union_le _ _
      _ = 0 := by rw [h0, hna]; simp
  have h2 : (μ : Measure ℝ) (Set.Ioi c) = 1 / 2 := by
    rw [← hc]; exact hmed
  have h3 : (μ : Measure ℝ) (Set.Iic c) + (μ : Measure ℝ) (Set.Ioi c) = 1 := by
    rw [← measure_union (Set.disjoint_left.2 fun x hx hx' => by
      simp only [Set.mem_Iic, Set.mem_Ioi] at hx hx'; linarith) measurableSet_Ioi,
      Set.Iic_union_Ioi, measure_univ]
  rw [h1, h2, zero_add] at h3
  norm_num at h3

end P11Aux

open InterviewSched P11Aux in
theorem solution {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv)
    {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (A : AdaptivePolicy n m S)
    (hbudget : ∀ s ω, (A.interviews s ω).card + 2 ≤ 2 * min m n)
    (hmatching : ∀ s ω, IsMatching (A.output s ω)) :
    ∃ E : Set (ValueTable n m × S), MeasurableSet E ∧
      E ⊆ {p | ¬ IsInterimStable I p.1 (A.interviews p.2 p.1) (A.output p.2 p.1)} ∧
      0 < (I.law.prod ν) E := by
  obtain ⟨⟨V0, hV⟩, ⟨U0, hU⟩⟩ := hI
  let B1 : Set (Fin n → Fin m → ℝ) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Iio V0
  let B2 : Set (Fin m → Fin n → ℝ) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Iio U0
  refine ⟨(B1 ×ˢ B2) ×ˢ Set.univ, ?_, ?_, ?_⟩
  · refine MeasurableSet.prod (MeasurableSet.prod ?_ ?_) MeasurableSet.univ
    · exact MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Iio
    · exact MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Iio
  · rintro ⟨ω, s⟩ ⟨⟨h1, h2⟩, -⟩ hst
    simp only [B1, B2, Set.mem_pi, Set.mem_univ, Set.mem_Iio, forall_const] at h1 h2
    obtain ⟨hmat, hZ, hnb⟩ := hst
    set Z := A.interviews s ω with hZdef
    set μ := A.output s ω with hμdef
    have hcard : Z.card < Fintype.card (Fin n × Fin m) := by
      have := hbudget s ω
      have hn := I.two_le_n
      have hm := I.two_le_m
      simp only [Fintype.card_prod, Fintype.card_fin]
      rcases le_total m n with h | h
      · rw [min_eq_left h] at this; nlinarith
      · rw [min_eq_right h] at this; nlinarith
    obtain ⟨⟨i, j⟩, hp⟩ : ∃ p, p ∉ Z := by
      by_contra hc
      push Not at hc
      have : Z = Finset.univ := Finset.eq_univ_of_forall hc
      rw [this, Finset.card_univ] at hcard
      exact lt_irrefl _ hcard
    apply hnb i j
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact hp (hZ i j h)
    · have hv : vZ I ω Z i j = V0 := by simp [vZ, hp, hV]
      rw [hv]
      unfold appVal
      split
      · exact WithBot.bot_lt_coe _
      · next j' hj' =>
        have hin := hZ i j' hj'
        simp only [vZ, hin, if_true]
        exact WithBot.coe_lt_coe.2 (h1 i j')
    · have hu : uZ I ω Z j i = U0 := by simp [uZ, hp, hU]
      rw [hu]
      unfold posVal
      split
      · exact WithBot.bot_lt_coe _
      · next i' hi' =>
        have hpm : μ i' = some j := by
          unfold partner at hi'
          have := List.find?_some hi'
          simpa using this
        have hin := hZ i' j hpm
        simp only [uZ, hin, if_true]
        exact WithBot.coe_lt_coe.2 (h2 j i')
  · rw [Measure.prod_prod, measure_univ, mul_one]
    unfold Instance.law
    rw [Measure.prod_prod]
    refine pos_iff_ne_zero.2 (mul_ne_zero ?_ ?_)
    · rw [Measure.pi_pi]
      refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      rw [Measure.pi_pi]
      refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
      exact half_below (I.F i j) (I.F_median i j) (I.F_noAtoms i j) V0 (hV i j)
    · rw [Measure.pi_pi]
      refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
      rw [Measure.pi_pi]
      refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      exact half_below (I.G j i) (I.G_median j i) (I.G_noAtoms j i) U0 (hU j i)
