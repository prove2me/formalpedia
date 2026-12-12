-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_countable_separating_tests
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T02:19:17.827146+00:00
-- url     : https://prove2.me/submissions/079af4ce-5752-4f63-931e-d55e2f26e9b4

import Mathlib
import Definitions.hex_72.hex_00.Def_FoundationsML_ModelSelection_EmpiricalRademacherComplexity_v2

open MeasureTheory
open FoundationsML.ModelSelection Set Classical
noncomputable section
set_option autoImplicit false
namespace SrmTrace

variable {X : Type*} {m : ℕ} {H : Set (X → ℝ)}

def scores (H : Set (X → ℝ)) (S : Fin m → X) (σ : Fin m → Bool) :=
  (fun h : X → ℝ => (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * h (S i)) '' H

lemma scores_finite (H : Set (X → ℝ)) (hb : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (S : Fin m → X) (σ : Fin m → Bool) : (scores H S σ).Finite := by
  apply (finite_range (fun v : Fin m → Bool =>
    (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (if v i then 1 else -1))).subset
  rintro _ ⟨h, hh, rfl⟩
  refine ⟨fun i => decide (h (S i) = 1), ?_⟩
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases hb h hh (S i) with hi|hi <;> norm_num [hi]

lemma strict_incl (hb : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (S : Fin m → X) (z : X) (mask : Fin m → Bool)
    (cover : ∀ g ∈ H, ∃ f ∈ H, ∀ i, f (S i) = (if mask i then (1:ℝ) else -1) * g z)
    (h : X → ℝ) (hh : h ∈ H)
    (extra : ∀ g ∈ H, ∃ i, h (S i) ≠ (if mask i then (1:ℝ) else -1) * g z) :
    EmpiricalRademacherComplexity H (fun _ : Fin m => z) < EmpiricalRademacherComplexity H S := by
  let A : Fin m → X := fun _ => z
  let e : (Fin m → Bool) → (Fin m → Bool) := fun σ i => if mask i then σ i else !(σ i)
  have he : Function.Involutive e := by
    intro σ
    ext i
    simp [e]
    split <;> simp_all
  have rewrite_score (σ : Fin m → Bool) (g : X → ℝ) :
      (1 / (m : ℝ)) * ∑ i, (if e σ i then (1 : ℝ) else -1) * g (A i) =
        (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
          ((if mask i then (1:ℝ) else -1) * g z) := by
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold e A
    cases mask i <;> cases σ i <;> simp
  unfold EmpiricalRademacherComplexity
  apply mul_lt_mul_of_pos_left _ (by positivity)
  change ∑ σ, sSup (scores H A σ) < ∑ σ, sSup (scores H S σ)
  rw [← Fintype.sum_bijective e he.bijective (fun σ => sSup (scores H A (e σ)))
    (fun σ => sSup (scores H A σ)) (fun _ => rfl)]
  apply Finset.sum_lt_sum
  · intro σ _
    refine csSup_le ⟨_, h, hh, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    dsimp only
    rw [rewrite_score]
    obtain ⟨f, hf, hfS⟩ := cover g hg
    exact le_csSup (scores_finite _ hb S σ).bddAbove ⟨f, hf, by simp [hfS]⟩
  · let σ : Fin m → Bool := fun i => decide (h (S i) = 1)
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    have hmax := (scores_finite _ hb A (e σ)).isCompact.sSup_mem
        (show (scores H A (e σ)).Nonempty from ⟨_, h, hh, rfl⟩)
    obtain ⟨g, hg, hval⟩ := hmax
    rw [← hval]
    dsimp only
    rw [rewrite_score]
    refine lt_of_lt_of_le ?_ (le_csSup (scores_finite _ hb S σ).bddAbove
      (show _ ∈ scores H S σ from ⟨h, hh, rfl⟩))
    obtain ⟨j, hj⟩ := extra g hg
    have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
    apply mul_lt_mul_of_pos_left _ (by positivity)
    apply Finset.sum_lt_sum
    · intro i _
      rcases hb h hh (S i) with hi|hi <;> rcases hb g hg z with hz|hz <;>
        cases mi : mask i <;> norm_num [σ, hi, hz, mi]
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      rcases hb h hh (S j) with hi|hi <;> rcases hb g hg z with hz|hz <;>
        cases mi : mask j <;> simp [σ, hi, hz, mi] at hj ⊢ <;> norm_num

def mix (m : ℕ) (x y : X) : Fin m → X := fun i => if i.val = 0 then x else y

lemma width_separates (hm : 2 ≤ m) (hb : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    {x y : X} {f h : X → ℝ} (hf : f ∈ H) (hh : h ∈ H)
    (hfeq : f x = f y) (hhx : h x ≠ f x) (hhy : h y = f y)
    (heqx : EmpiricalRademacherComplexity H (mix m x y) =
      EmpiricalRademacherComplexity H (fun _ : Fin m => x))
    (heqy : EmpiricalRademacherComplexity H (mix m x y) =
      EmpiricalRademacherComplexity H (fun _ : Fin m => y)) : False := by
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  by_cases hy : ∀ g ∈ H, g y = f y
  · apply (ne_of_lt (strict_incl hb (mix m x y) y (fun _ => true) ?_ h hh ?_)) heqy.symm
    · intro g hg
      refine ⟨f, hf, fun l => ?_⟩
      simp [mix, hy g hg, apply_ite f, hfeq]
    · intro g hg
      exact ⟨i, by simpa [mix, i, hy g hg, ← hfeq] using hhx⟩
  push Not at hy
  obtain ⟨g, hg, hgy⟩ := hy
  by_cases hgx : g x = f x
  · apply (ne_of_lt (strict_incl hb (mix m x y) x (fun l => decide (l.val = 0)) ?_ f hf ?_)) heqx.symm
    · intro a ha
      by_cases hax : a x = f x
      · refine ⟨g, hg, fun l => ?_⟩
        simp only [mix, apply_ite g, decide_eq_true_eq]
        have := hb g hg y
        have := hb f hf y
        split <;> grind
      · refine ⟨h, hh, fun l => ?_⟩
        simp only [mix, apply_ite h, decide_eq_true_eq]
        have := hb a ha x
        have := hb f hf x
        have := hb h hh x
        split <;> grind
    · intro a ha
      by_cases ha' : f x = a x
      · exact ⟨j, by simp [mix,j, ← hfeq, ← ha']; have := hb f hf x; grind⟩
      · exact ⟨i, by simpa [mix,i] using ha'⟩
  · apply (ne_of_lt (strict_incl hb (mix m x y) x (fun _ => true) ?_ h hh ?_)) heqx.symm
    · intro a ha
      by_cases hax : a x = f x
      · exact ⟨f, hf, fun l => by simp [mix, hax, apply_ite f, hfeq]⟩
      · refine ⟨g, hg, fun l => ?_⟩
        have := hb a ha x
        have := hb f hf x
        have := hb g hg x
        have := hb g hg y
        simp only [mix, apply_ite g]
        split <;> grind
    · intro a ha
      by_cases hax : a x = f x
      · exact ⟨i, by simpa [mix, i, hax] using hhx⟩
      · exact ⟨j, by simpa [mix, j, hhy, ←hfeq] using Ne.symm hax⟩

theorem measurable_agreement [MeasurableSpace X] (hm : 2 ≤ m)
    (hb : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1) (hM : ∀ h ∈ H, Measurable h)
    (hR : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity H S)) :
    MeasurableSet {p : X × X | ∀ h ∈ H, h p.1 = h p.2} := by
  rcases H.eq_empty_or_nonempty with rfl | ⟨f, hf⟩
  · simp
  let D : X → ℝ := fun x => EmpiricalRademacherComplexity H (fun _ : Fin m => x)
  let W : X × X → ℝ := fun p => EmpiricalRademacherComplexity H (mix m p.1 p.2)
  have hD : Measurable D := hR.comp (measurable_pi_lambda _ (fun _ => measurable_id))
  have hW : Measurable W := by
    apply hR.comp
    apply measurable_pi_lambda
    intro i
    simp only [mix]
    split <;> first | exact measurable_fst | exact measurable_snd
  have hA : ∀ x y : X, (∀ h ∈ H, h x = h y) → W (x,y) = D x := by
    intro x y hxy
    change EmpiricalRademacherComplexity H (mix m x y) =
      EmpiricalRademacherComplexity H (fun _ : Fin m => x)
    unfold EmpiricalRademacherComplexity
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    apply congrArg sSup
    apply Set.image_congr
    intro h hh
    simp [mix, apply_ite h, hxy h hh]
  suffices {p : X × X | ∀ h ∈ H, h p.1 = h p.2} =
      {p : X × X | f p.1 = f p.2} ∩ {p | W p = D p.1} ∩ {p | W p = D p.2} ∩
      {p | W p.swap = D p.2} ∩ {p | W p.swap = D p.1} by
    rw [this]
    exact ((((measurableSet_eq_fun ((hM _ hf).comp measurable_fst) ((hM _ hf).comp measurable_snd)).inter
      (measurableSet_eq_fun hW (hD.comp measurable_fst))).inter
      (measurableSet_eq_fun hW (hD.comp measurable_snd))).inter
      (measurableSet_eq_fun (hW.comp measurable_swap) (hD.comp measurable_snd))).inter
      (measurableSet_eq_fun (hW.comp measurable_swap) (hD.comp measurable_fst))
  ext ⟨x,y⟩
  simp only [mem_ofPred_eq, mem_inter_iff, Prod.swap_prod_mk]
  constructor
  · intro he
    have hed : D x = D y := by
      unfold D EmpiricalRademacherComplexity
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      apply congrArg sSup
      apply Set.image_congr
      intro h hh
      simp [he h hh]
    have hw1 := hA x y he
    have hw2 := hA y x (fun h hh => (he h hh).symm)
    exact ⟨⟨⟨⟨he f hf, hw1⟩, hw1.trans hed⟩, hw2⟩, hw2.trans hed.symm⟩
  · rintro ⟨⟨⟨⟨hfeq, h1⟩, h2⟩, h3⟩, h4⟩ h hh
    by_contra hne
    have := hb h hh x
    have := hb h hh y
    have := hb f hf x
    by_cases hxy : h y = f y
    · exact width_separates hm hb hf hh hfeq (by grind) hxy h1 h2
    · exact width_separates hm hb hf hh hfeq.symm hxy (by grind) h3 h4

theorem measurable_probe [MeasurableSpace X] (r : Set (X × X)) (hr : MeasurableSet r) :
    ∃ C : Set (Set X), C.Countable ∧ (∀ s ∈ C, MeasurableSet s) ∧
      ∀ x y : X, (∀ s ∈ C, x ∈ s ↔ y ∈ s) → ∀ z : X, ((x,z) ∈ r ↔ (y,z) ∈ r) := by
  rw [← generateFrom_prod] at hr
  induction r, hr using MeasurableSpace.generateFrom_induction with
  | hC t ht _ =>
    obtain ⟨a, ha, b, _, rfl⟩ := ht
    refine ⟨{a}, countable_singleton _, by simpa using ha, ?_⟩
    intro x y hxy z
    simp [hxy a (by simp)]
  | empty => exact ⟨∅, countable_empty, by simp⟩
  | compl t _ ih =>
    obtain ⟨C, hc, hm, he⟩ := ih
    exact ⟨C, hc, hm, fun x y hxy z => not_congr (he x y hxy z)⟩
  | iUnion t _ ih =>
    choose C hc hm he using ih
    refine ⟨⋃ n, C n, countable_iUnion hc, ?_, ?_⟩
    · intro s hs
      obtain ⟨i, hi⟩ := mem_iUnion.mp hs
      exact hm i s hi
    intro x y hxy z
    simp only [mem_iUnion]
    exact exists_congr (fun i => he i x y (fun s hs => hxy s (mem_iUnion.mpr ⟨i,hs⟩)) z)

theorem simultaneous_probes [MeasurableSpace X] (hm : 2 ≤ m)
    {Hk : ℕ → Set (X → ℝ)} (hb : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hM : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hR : ∀ k, 1 ≤ k → Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S)) :
    ∃ C : Set (Set X), C.Countable ∧ (∀ s ∈ C, MeasurableSet s) ∧
      ∀ x y : X, (∀ s ∈ C, x ∈ s ↔ y ∈ s) → ∀ k, 1 ≤ k → ∀ h ∈ Hk k, h x = h y := by
  have hmR : MeasurableSet {p : X × X | ∀ k, 1 ≤ k → ∀ h ∈ Hk k, h p.1 = h p.2} := by
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro hk
    simpa only [ofPred_forall] using measurable_agreement hm (hb k hk) (hM k hk) (hR k hk)
  obtain ⟨C, hc, hcm, he⟩ := measurable_probe _ hmR
  exact ⟨C, hc, hcm, fun x y hxy => (he x y hxy y).mpr (fun _ _ _ _ => rfl)⟩
end SrmTrace

theorem solution {X : Type*} [MeasurableSpace X] {m : ℕ} (hm : 2 ≤ m)
    {Hk : ℕ → Set (X → ℝ)} (hb : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hM : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hR : ∀ k, 1 ≤ k → Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S)) :
    ∃ C : Set (Set X), C.Countable ∧ (∀ s ∈ C, MeasurableSet s) ∧
      ∀ x y : X, (∀ s ∈ C, x ∈ s ↔ y ∈ s) → ∀ k, 1 ≤ k → ∀ h ∈ Hk k, h x = h y := by
  exact SrmTrace.simultaneous_probes hm hb hM hR
