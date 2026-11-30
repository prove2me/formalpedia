-- Prove2me | solution 1 for FoundationsML.ModelSelection.nonstrict_margin_loss_excess_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:40:25.417028+00:00
-- url     : https://prove2.me/submissions/f827e271-16fd-4bcf-9408-a013a224db23

import Mathlib

open MeasureTheory

namespace FoundationsML.ModelSelection.EX44Aux

lemma int_bdd {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f DX :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hC x))

lemma ind_meas {X : Type*} [MeasurableSpace X] (s : Set X) (hs : MeasurableSet s)
    (p : X → Prop) [DecidablePred p] (hp : {x | p x} = s) :
    Measurable (fun x => if p x then (1 : ℝ) else 0) := by
  subst hp; exact Measurable.ite hs measurable_const measurable_const

lemma pointwise (e u : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    e * (if u ≤ 0 then (1 : ℝ) else 0) + (1 - e) * (if 0 ≤ u then (1 : ℝ) else 0) -
        min e (1 - e) =
      2 * |e - 1 / 2| * (if u * (e - 1 / 2) < 0 then (1 : ℝ) else 0) +
        (if u = 0 then (1 : ℝ) else 0) * (1 / 2 + |e - 1 / 2|) := by
  rcases lt_trichotomy u 0 with hu | hu | hu <;>
    rcases lt_trichotomy e (1 / 2) with he | he | he
  · rw [if_pos hu.le, if_neg (not_le.2 hu), if_neg (show ¬ u * (e - 1/2) < 0 by nlinarith),
      if_neg hu.ne, min_eq_left (by linarith)]; ring
  · subst he; rw [if_pos hu.le, if_neg (not_le.2 hu), if_neg (by norm_num), if_neg hu.ne]
    norm_num
  · rw [if_pos hu.le, if_neg (not_le.2 hu), if_pos (show u * (e - 1/2) < 0 by nlinarith),
      if_neg hu.ne, min_eq_right (by linarith), abs_of_pos (by linarith)]; ring
  · subst hu; rw [if_pos le_rfl, if_neg (by norm_num), if_pos rfl,
      min_eq_left (by linarith), abs_of_neg (by linarith)]; ring
  · subst hu; subst he; norm_num
  · subst hu; rw [if_pos le_rfl, if_neg (by norm_num), if_pos rfl,
      min_eq_right (by linarith), abs_of_pos (by linarith)]; ring
  · rw [if_neg (not_le.2 hu), if_pos hu.le, if_pos (show u * (e - 1/2) < 0 by nlinarith),
      if_neg hu.ne', min_eq_left (by linarith), abs_of_neg (by linarith)]; ring
  · subst he; rw [if_neg (not_le.2 hu), if_pos hu.le, if_neg (by norm_num), if_neg hu.ne']
    norm_num
  · rw [if_neg (not_le.2 hu), if_pos hu.le, if_neg (show ¬ u * (e - 1/2) < 0 by nlinarith),
      if_neg hu.ne', min_eq_right (by linarith)]; ring

end FoundationsML.ModelSelection.EX44Aux

open FoundationsML.ModelSelection.EX44Aux in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    (∀ h : X → ℝ, Measurable h →
      (∫ x, (η x * (if h x ≤ 0 then (1 : ℝ) else 0) +
          (1 - η x) * (if 0 ≤ h x then (1 : ℝ) else 0)) ∂DX) -
        ∫ x, min (η x) (1 - η x) ∂DX =
      ∫ x, (2 * |η x - 1 / 2| * (if h x * (η x - 1 / 2) < 0 then (1 : ℝ) else 0) +
          (if h x = 0 then (1 : ℝ) else 0) * (1 / 2 + |η x - 1 / 2|)) ∂DX) ∧
    ∃ h₀ : X → ℝ, Measurable h₀ ∧
      ∫ x, (η x * (if h₀ x ≤ 0 then (1 : ℝ) else 0) +
          (1 - η x) * (if 0 ≤ h₀ x then (1 : ℝ) else 0)) ∂DX =
        ∫ x, min (η x) (1 - η x) ∂DX := by
  have hid : ∀ h : X → ℝ, Measurable h →
      (∫ x, (η x * (if h x ≤ 0 then (1 : ℝ) else 0) +
          (1 - η x) * (if 0 ≤ h x then (1 : ℝ) else 0)) ∂DX) -
        ∫ x, min (η x) (1 - η x) ∂DX =
      ∫ x, (2 * |η x - 1 / 2| * (if h x * (η x - 1 / 2) < 0 then (1 : ℝ) else 0) +
          (if h x = 0 then (1 : ℝ) else 0) * (1 / 2 + |η x - 1 / 2|)) ∂DX := by
    intro h hh
    have m1 : Measurable (fun x => if h x ≤ 0 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le hh measurable_const) measurable_const measurable_const
    have m2 : Measurable (fun x => if 0 ≤ h x then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le measurable_const hh) measurable_const measurable_const
    have i1 : Integrable (fun x => η x * (if h x ≤ 0 then (1 : ℝ) else 0) +
        (1 - η x) * (if 0 ≤ h x then (1 : ℝ) else 0)) DX := by
      refine int_bdd DX _ ((hη_meas.mul m1).add ((measurable_const.sub hη_meas).mul m2)) 1
        (fun x => ?_)
      obtain ⟨a, b⟩ := hη x
      rw [abs_le]; split_ifs <;> constructor <;> linarith
    have i2 : Integrable (fun x => min (η x) (1 - η x)) DX := by
      refine int_bdd DX _ (hη_meas.min (measurable_const.sub hη_meas)) 1 (fun x => ?_)
      obtain ⟨a, b⟩ := hη x
      rw [abs_le]; constructor
      · exact le_trans (by norm_num) (le_min a (by linarith))
      · exact (min_le_left _ _).trans b
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    obtain ⟨a, b⟩ := hη x
    exact pointwise (η x) (h x) a b
  refine ⟨hid, fun x => if η x = 1 / 2 then 1 else η x - 1 / 2, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_eq_fun hη_meas measurable_const) measurable_const
      (hη_meas.sub measurable_const)
  · have hm : Measurable (fun x => if η x = 1 / 2 then (1 : ℝ) else η x - 1 / 2) :=
      Measurable.ite (measurableSet_eq_fun hη_meas measurable_const) measurable_const
        (hη_meas.sub measurable_const)
    have := hid _ hm
    have hz : (fun x => 2 * |η x - 1 / 2| *
        (if (if η x = 1 / 2 then (1 : ℝ) else η x - 1 / 2) * (η x - 1 / 2) < 0
          then (1 : ℝ) else 0) +
        (if (if η x = 1 / 2 then (1 : ℝ) else η x - 1 / 2) = 0 then (1 : ℝ) else 0) *
          (1 / 2 + |η x - 1 / 2|)) = fun _ => 0 := by
      funext x
      by_cases he : η x = 1 / 2
      · simp [he]
      · have h1 : η x - 1 / 2 ≠ 0 := sub_ne_zero.2 he
        rw [if_neg he, if_neg (not_lt.2 (mul_self_nonneg _)), if_neg h1]; ring
    rw [hz, integral_zero] at this
    linarith
