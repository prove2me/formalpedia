-- Prove2me | solution 1 for FoundationsML.ModelSelection.single_hypothesis_two_sided
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:45:53.501923+00:00
-- url     : https://prove2.me/submissions/a69f3465-a60f-404f-bd2d-497bd058dbfd

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Theorems.hex_e4.hex_48.Thm_FoundationsML_ModelSelection_binary_uniform_deviation_pointwise
import Theorems.hex_8e.hex_96.Thm_FoundationsML_ModelSelection_single_hypothesis_empirical_upper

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

lemma compl_le_of_prob' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) {d : ℝ} (h : 1 - d ≤ (μ s).toReal) :
    μ sᶜ ≤ ENNReal.ofReal d := by
  rw [prob_compl_eq_one_sub hs]
  rw [← ENNReal.ofReal_toReal (a := 1 - μ s) (by simp)]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one]; linarith

end FoundationsML.ModelSelection.SRMAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.SRMAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (h : X → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1) (hmeas : Measurable h)
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    MeasurableSet {S : Fin m → X | |EmpiricalError S c h - GeneralizationError D c h| ≤
        Real.sqrt (Real.log (2 / δ) / (2 * m))} ∧
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X |
        |EmpiricalError S c h - GeneralizationError D c h| ≤
        Real.sqrt (Real.log (2 / δ) / (2 * m))}).toReal := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set t := Real.sqrt (Real.log (2 / δ) / (2 * m)) with ht
  have hδ2 : 0 < δ / 2 := by linarith
  have hδ21 : δ / 2 < 1 := by linarith
  have hlog : Real.log (1 / (δ / 2)) = Real.log (2 / δ) := by congr 1; field_simp
  -- upper tail: R̂ ≤ R + t
  have hU := FoundationsML.ModelSelection.single_hypothesis_empirical_upper D c hc hc_meas h hh hmeas
    m hm (δ / 2) hδ2 hδ21
  rw [hlog] at hU
  -- lower tail: R ≤ R̂ + t, from the uniform bound on {h}
  have hL0 := FoundationsML.ModelSelection.binary_uniform_deviation_pointwise D c hc hc_meas
    {h} (Set.singleton_nonempty _) (by intro g hg; rw [hg]; exact hh)
    (by intro g hg; rw [hg]; exact hmeas) {h} (Set.countable_singleton _)
    le_rfl (by intro g hg; exact ⟨fun _ => g, fun _ => hg, fun x => tendsto_const_nhds⟩)
    m hm (δ / 2) hδ2 hδ21
  rw [rc_singleton, hlog] at hL0
  have hset : {S : Fin m → X | ∀ g ∈ ({h} : Set (X → ℝ)),
      GeneralizationError D c g ≤ EmpiricalError S c g + 0 + t} =
      {S : Fin m → X | GeneralizationError D c h ≤ EmpiricalError S c h + t} := by
    ext S; simp only [Set.mem_singleton_iff, forall_eq, Set.mem_setOf_eq, add_zero]
  rw [hset] at hL0
  set E1 := {S : Fin m → X | EmpiricalError S c h ≤ GeneralizationError D c h + t} with hE1
  set E2 := {S : Fin m → X | GeneralizationError D c h ≤ EmpiricalError S c h + t} with hE2
  have hE : {S : Fin m → X | |EmpiricalError S c h - GeneralizationError D c h| ≤ t} = E1 ∩ E2 := by
    ext S; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, hE1, hE2, abs_le]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  rw [hE]
  have hmeasE : MeasurableSet (E1 ∩ E2) := hU.1.inter hL0.1
  refine ⟨hmeasE, ?_⟩
  have hc1 := compl_le_of_prob' μ hU.1 hU.2
  have hc2 := compl_le_of_prob' μ hL0.1 hL0.2
  have hcomp : μ (E1 ∩ E2)ᶜ ≤ ENNReal.ofReal δ := by
    rw [Set.compl_inter]
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add hc1 hc2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add hδ2.le hδ2.le]; congr 1; ring
  have huniv : (1 : ENNReal) ≤ μ (E1 ∩ E2) + ENNReal.ofReal δ := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ = μ ((E1 ∩ E2) ∪ (E1 ∩ E2)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ (E1 ∩ E2) + μ (E1 ∩ E2)ᶜ := measure_union_le _ _
      _ ≤ μ (E1 ∩ E2) + ENNReal.ofReal δ := add_le_add le_rfl hcomp
  have hfin : μ (E1 ∩ E2) ≠ ⊤ := measure_ne_top _ _
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) huniv
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ.le,
    ENNReal.toReal_one] at this
  linarith
