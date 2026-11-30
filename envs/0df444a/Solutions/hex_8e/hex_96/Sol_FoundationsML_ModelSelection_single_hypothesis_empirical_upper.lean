-- Prove2me | solution 1 for FoundationsML.ModelSelection.single_hypothesis_empirical_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:01:31.817905+00:00
-- url     : https://prove2.me/submissions/8fcae981-8cba-4b72-86fa-1ccb32e5672d

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Theorems.hex_e4.hex_48.Thm_FoundationsML_ModelSelection_binary_uniform_deviation_pointwise

open MeasureTheory

namespace FoundationsML.ModelSelection.SRMAux
open FoundationsML.ModelSelection

lemma sum_sign_eq_zero {m : ℕ} (i : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) = 0 := by
  have hinv : Function.Involutive (fun σ : Fin m → Bool => fun j => !σ j) := by
    intro σ; funext j; simp
  have h := Fintype.sum_equiv (hinv.toPerm _) (fun σ : Fin m → Bool => (if σ i then (1 : ℝ) else -1))
    (fun σ => -(if σ i then (1 : ℝ) else -1)) (by
      intro σ; simp only [Function.Involutive.coe_toPerm]
      rcases Bool.eq_false_or_eq_true (σ i) with h | h <;> simp [h])
  rw [Finset.sum_neg_distrib] at h
  linarith

lemma sum_lin_eq_zero {X : Type*} {m : ℕ} (S : Fin m → X) (g : X → ℝ) :
    ∑ σ : Fin m → Bool, (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i) = 0 := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_sign_eq_zero, zero_mul, Finset.sum_const_zero, mul_zero]

lemma erc_nonneg {X : Type*} {m : ℕ} (H : Set (X → ℝ)) (hne : H.Nonempty)
    (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1) (S : Fin m → X) :
    0 ≤ EmpiricalRademacherComplexity H S := by
  unfold EmpiricalRademacherComplexity
  obtain ⟨h0, hh0⟩ := hne
  apply mul_nonneg (by positivity)
  rw [← sum_lin_eq_zero S h0]
  apply Finset.sum_le_sum; intro σ _
  refine le_csSup ?_ (Set.mem_image_of_mem _ hh0)
  refine ⟨∑ i : Fin m, (1 / (m : ℝ)), ?_⟩
  rintro y ⟨p, hp, rfl⟩
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  have : 0 ≤ 1 / (m : ℝ) := by positivity
  rcases hH p hp (S i) with h | h <;> split_ifs <;> rw [h] <;> nlinarith

lemma rc_nonneg {X : Type*} [MeasurableSpace X] (D : Measure X) {m : ℕ} (H : Set (X → ℝ))
    (hne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1) :
    0 ≤ RademacherComplexity D H m :=
  integral_nonneg (fun S => erc_nonneg H hne hH S)

lemma rc_singleton {X : Type*} [MeasurableSpace X] (D : Measure X) {m : ℕ} (g : X → ℝ) :
    RademacherComplexity D {g} m = 0 := by
  unfold RademacherComplexity EmpiricalRademacherComplexity
  simp only [Set.image_singleton, csSup_singleton]
  simp_rw [sum_lin_eq_zero, mul_zero, integral_zero]

lemma genErr_neg {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c h : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hh : ∀ x, h x = 1 ∨ h x = -1)
    (hcm : Measurable c) (hhm : Measurable h) :
    GeneralizationError D c (fun x => -h x) = 1 - GeneralizationError D c h := by
  unfold GeneralizationError
  have hs : {x | -h x ≠ c x} = {x | h x ≠ c x}ᶜ := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_not]
    rcases hc x with h1 | h1 <;> rcases hh x with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hms : MeasurableSet {x | h x ≠ c x} := (measurableSet_eq_fun hhm hcm).compl
  rw [hs, prob_compl_eq_one_sub hms,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

lemma empErr_neg {X : Type*} {m : ℕ} (hm : 0 < m) (S : Fin m → X)
    (c h : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    EmpiricalError S c (fun x => -h x) = 1 - EmpiricalError S c h := by
  classical
  unfold EmpiricalError
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hfilt : Finset.univ.filter (fun i : Fin m => -h (S i) ≠ c (S i)) =
      Finset.univ.filter (fun i : Fin m => ¬ (h (S i) ≠ c (S i))) := by
    apply Finset.filter_congr; intro i _
    rcases hc (S i) with h1 | h1 <;> rcases hh (S i) with h2 | h2 <;> rw [h1, h2] <;> norm_num
  rw [hfilt]
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin m => h (S i) ≠ c (S i))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  have h2 : ((Finset.univ.filter (fun i : Fin m => ¬ (h (S i) ≠ c (S i)))).card : ℝ) =
      m - ((Finset.univ.filter (fun i : Fin m => h (S i) ≠ c (S i))).card : ℝ) := by
    have h3 := congrArg (fun n : ℕ => (n : ℝ)) this
    push_cast at h3; linarith
  rw [h2]; field_simp

end FoundationsML.ModelSelection.SRMAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.SRMAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (h : X → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1) (hmeas : Measurable h)
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    MeasurableSet {S : Fin m → X | EmpiricalError S c h ≤
        GeneralizationError D c h + Real.sqrt (Real.log (1 / δ) / (2 * m))} ∧
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X | EmpiricalError S c h ≤
        GeneralizationError D c h + Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by
  have hnpm : ∀ x, (fun x => -h x) x = 1 ∨ (fun x => -h x) x = -1 := by
    intro x; rcases hh x with h1 | h1 <;> simp [h1]
  have hUD := FoundationsML.ModelSelection.binary_uniform_deviation_pointwise D c hc hc_meas
    {fun x => -h x} (Set.singleton_nonempty _) (by intro g hg; rw [hg]; exact hnpm)
    (by intro g hg; rw [hg]; exact hmeas.neg) {fun x => -h x} (Set.countable_singleton _)
    le_rfl (by intro g hg; exact ⟨fun _ => g, fun _ => hg, fun x => tendsto_const_nhds⟩)
    m hm δ hδ hδ1
  rw [rc_singleton] at hUD
  have hset : {S : Fin m → X | ∀ g ∈ ({fun x => -h x} : Set (X → ℝ)),
      GeneralizationError D c g ≤ EmpiricalError S c g + 0 +
        Real.sqrt (Real.log (1 / δ) / (2 * m))} =
      {S : Fin m → X | EmpiricalError S c h ≤
        GeneralizationError D c h + Real.sqrt (Real.log (1 / δ) / (2 * m))} := by
    ext S
    simp only [Set.mem_singleton_iff, forall_eq, Set.mem_setOf_eq]
    rw [genErr_neg D c h hc hh hc_meas hmeas, empErr_neg hm S c h hc hh]
    constructor <;> intro H <;> linarith
  rw [hset] at hUD
  exact hUD
