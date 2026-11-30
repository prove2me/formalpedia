-- Prove2me | solution 1 for FoundationsML.MultiClass.theta_margin_rademacher_le_proj1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:51:21.307011+00:00
-- url     : https://prove2.me/submissions/5c882092-3210-4a9c-ba2f-5ddf4dfc7790

import Theorems.hex_bf.hex_81.Thm_FoundationsML_MultiClass_true_label_rademacher_le_proj1
import Theorems.hex_b8.hex_04.Thm_FoundationsML_MultiClass_max_term_rademacher_le_proj1
import Theorems.hex_42.hex_40.Thm_FoundationsML_MultiClass_erc_add_le
import Theorems.hex_73.hex_ca.Thm_FoundationsML_MultiClass_erc_sign_flip_eq

open FoundationsML.MultiClass

namespace ThetaRad

lemma avg_abs_le {m : ℕ} (hm : 0 < m) (c : Fin m → ℝ) (M : ℝ) (h : ∀ i, |c i| ≤ M) :
    |(1 / (m : ℝ)) * ∑ i, c i| ≤ M := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / m)]
  calc 1 / (m : ℝ) * |∑ i, c i| ≤ 1 / (m : ℝ) * ∑ _i : Fin m, M := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp


lemma avg_bdd {Z : Type*} {m : ℕ} (F : Set (Z → ℝ)) (S : Fin m → Z) (M : ℝ)
    (hFb : ∀ f ∈ F, ∀ i, |f (S i)| ≤ M) (σ : Fin m → Bool) :
    BddAbove ((fun g : Z → ℝ =>
      (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' F) := by
  refine ⟨|M|, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · refine le_trans (le_abs_self _) (avg_abs_le hm _ |M| fun i => ?_)
    rw [abs_mul]
    have h1 : |(if σ i then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
    rw [h1, one_mul]
    exact (hFb g hg i).trans (le_abs_self M)

lemma abs_iSup_le {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) (B : ℝ)
    (hu : ∀ j, |u j| ≤ B) : |⨆ j, u j| ≤ B := by
  rw [abs_le]
  obtain ⟨j0⟩ := (inferInstance : Nonempty ι)
  constructor
  · have := (abs_le.1 (hu j0)).1
    exact le_trans this (le_ciSup (Set.finite_range u).bddAbove j0)
  · exact ciSup_le (fun j => (abs_le.1 (hu j)).2)



lemma erc_mono {Z : Type*} {m : ℕ} (F G : Set (Z → ℝ)) (hFG : F ⊆ G) (hF : F.Nonempty)
    (S : Fin m → Z) (M : ℝ) (hGb : ∀ g ∈ G, ∀ i, |g (S i)| ≤ M) :
    EmpiricalRademacherComplexity F S ≤ EmpiricalRademacherComplexity G S := by
  unfold EmpiricalRademacherComplexity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro σ _
  exact csSup_le_csSup (avg_bdd G S M hGb σ) (hF.image _) (Set.image_mono hFG)

end ThetaRad

open ThetaRad in
theorem solution {X : Type*} (k : ℕ) (hk : 1 ≤ k)
    (H : Set (X × Fin k → ℝ)) (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z, |h z| ≤ M)
    (f : X → Fin k) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) (S : Fin m → X) :
    EmpiricalRademacherComplexity
        {g : X → ℝ | ∃ h ∈ H, g = fun x =>
          h (x, f x) - ⨆ y : Fin k, (h (x, y) - 2 * ρ * (if y = f x then 1 else 0))} S ≤
      2 * (k : ℝ) * EmpiricalRademacherComplexity (Proj1 H) S := by
  have hTL := true_label_rademacher_le_proj1 k H hHb f m S
  have hMT := max_term_rademacher_le_proj1 k hk H hHb f ρ hρ m S
  rcases H.eq_empty_or_nonempty with hH | hne
  · subst hH
    have e1 : {g : X → ℝ | ∃ h ∈ (∅ : Set (X × Fin k → ℝ)), g = fun x =>
          h (x, f x) - ⨆ y : Fin k, (h (x, y) - 2 * ρ * (if y = f x then 1 else 0))} = ∅ := by
      ext g; simp
    have e2 : Proj1 (∅ : Set (X × Fin k → ℝ)) = ∅ := by
      ext g; simp [Proj1]
    rw [e1, e2]
    simp [EmpiricalRademacherComplexity]
  obtain ⟨M, hM⟩ := hHb
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  set bf : (X × Fin k → ℝ) → X → ℝ := fun h x =>
    ⨆ y : Fin k, (h (x, y) - 2 * ρ * (if y = f x then 1 else 0)) with hbf
  set A : Set (X → ℝ) := {g | ∃ h ∈ H, g = fun x => h (x, f x)} with hA
  set B : Set (X → ℝ) := {g | ∃ h ∈ H, g = bf h} with hB
  set NB : Set (X → ℝ) := {g | ∃ h ∈ H, g = fun x => -(bf h x)} with hNB
  set C : Set (X → ℝ) := {g | ∃ h ∈ H, g = fun x =>
          h (x, f x) - ⨆ y : Fin k, (h (x, y) - 2 * ρ * (if y = f x then 1 else 0))} with hC
  set M' : ℝ := |M| + 2 * ρ with hM'
  have hhb : ∀ h ∈ H, ∀ z, |h z| ≤ M' := fun h hh z =>
    (hM h hh z).trans (by rw [hM']; linarith [le_abs_self M])
  have hbfb : ∀ h ∈ H, ∀ x, |bf h x| ≤ M' := by
    intro h hh x
    apply abs_iSup_le
    intro y
    have h1 := abs_le.1 ((hM h hh (x, y)).trans (le_abs_self M))
    rw [abs_le]
    constructor <;> split_ifs <;> nlinarith
  have hAb : ∀ g ∈ A, ∀ i, |g (S i)| ≤ M' := by
    rintro _ ⟨h, hh, rfl⟩ i; exact hhb h hh _
  have hNBb : ∀ g ∈ NB, ∀ i, |g (S i)| ≤ M' := by
    rintro _ ⟨h, hh, rfl⟩ i; simpa [abs_neg] using hbfb h hh (S i)
  have hsub : C ⊆ Set.image2 (fun f g : X → ℝ => fun z => f z + g z) A NB := by
    rintro _ ⟨h, hh, rfl⟩
    refine ⟨_, ⟨h, hh, rfl⟩, _, ⟨h, hh, rfl⟩, ?_⟩
    funext x; simp only [hbf]; ring
  obtain ⟨h0, hh0⟩ := hne
  have hCne : C.Nonempty := ⟨_, h0, hh0, rfl⟩
  have h1 : EmpiricalRademacherComplexity C S ≤
      EmpiricalRademacherComplexity (Set.image2 (fun f g : X → ℝ => fun z => f z + g z) A NB) S :=
    erc_mono C _ hsub hCne S (M' + M') (by
      rintro _ ⟨a, ha, b, hb, rfl⟩ i
      exact (abs_add_le _ _).trans (add_le_add (hAb a ha i) (hNBb b hb i)))
  have h2 := erc_add_le A NB ⟨_, h0, hh0, rfl⟩ ⟨_, h0, hh0, rfl⟩ S M' hAb hNBb
  have h3 : EmpiricalRademacherComplexity NB S = EmpiricalRademacherComplexity B S := by
    rw [← erc_sign_flip_eq B S (fun _ => -1) (fun _ => Or.inr rfl)]
    unfold EmpiricalRademacherComplexity
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    ext t
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      refine ⟨bf h, ⟨h, hh, rfl⟩, ?_⟩
      simp only [mul_neg, mul_one, neg_mul]
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      refine ⟨fun x => -(bf h x), ⟨h, hh, rfl⟩, ?_⟩
      simp only [mul_neg, mul_one, neg_mul]
  calc EmpiricalRademacherComplexity C S
      ≤ EmpiricalRademacherComplexity A S + EmpiricalRademacherComplexity NB S := h1.trans h2
    _ = EmpiricalRademacherComplexity A S + EmpiricalRademacherComplexity B S := by rw [h3]
    _ ≤ (k : ℝ) * EmpiricalRademacherComplexity (Proj1 H) S +
          (k : ℝ) * EmpiricalRademacherComplexity (Proj1 H) S := add_le_add hTL hMT
    _ = _ := by ring
