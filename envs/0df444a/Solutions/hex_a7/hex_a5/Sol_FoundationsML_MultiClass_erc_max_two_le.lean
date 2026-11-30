-- Prove2me | solution 1 for FoundationsML.MultiClass.erc_max_two_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:43:49.142138+00:00
-- url     : https://prove2.me/submissions/cb26272d-9405-4cf2-8043-c27b09601a02

import Theorems.hex_42.hex_40.Thm_FoundationsML_MultiClass_erc_add_le
import Theorems.hex_1a.hex_68.Thm_FoundationsML_MultiClass_erc_abs_sub_le

open FoundationsML.MultiClass
open scoped Pointwise

namespace MaxTwo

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

lemma erc_mono {Z : Type*} {m : ℕ} (F G : Set (Z → ℝ)) (hFG : F ⊆ G) (hF : F.Nonempty)
    (S : Fin m → Z) (M : ℝ) (hGb : ∀ g ∈ G, ∀ i, |g (S i)| ≤ M) :
    EmpiricalRademacherComplexity F S ≤ EmpiricalRademacherComplexity G S := by
  unfold EmpiricalRademacherComplexity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro σ _
  exact csSup_le_csSup (avg_bdd G S M hGb σ) (hF.image _) (Set.image_mono hFG)


lemma erc_half {Z : Type*} {m : ℕ} (G : Set (Z → ℝ)) (S : Fin m → Z) :
    EmpiricalRademacherComplexity ((fun g : Z → ℝ => fun z => (1 / 2 : ℝ) * g z) '' G) S
      = (1 / 2 : ℝ) * EmpiricalRademacherComplexity G S := by
  unfold EmpiricalRademacherComplexity
  have key : ∀ σ : Fin m → Bool, sSup ((fun g : Z → ℝ =>
      (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) ''
        ((fun g : Z → ℝ => fun z => (1 / 2 : ℝ) * g z) '' G))
      = (1 / 2 : ℝ) * sSup ((fun g : Z → ℝ =>
      (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G) := by
    intro σ
    have hset : (fun g : Z → ℝ =>
        (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) ''
          ((fun g : Z → ℝ => fun z => (1 / 2 : ℝ) * g z) '' G)
        = (1 / 2 : ℝ) • ((fun g : Z → ℝ =>
        (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' G) := by
      rw [Set.image_image, ← Set.image_smul, Set.image_image]
      apply Set.image_congr
      intro g _
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hset, Real.sSup_smul_of_nonneg (by norm_num), smul_eq_mul]
  simp_rw [key, ← Finset.mul_sum]
  ring

end MaxTwo

open MaxTwo in
theorem solution {X : Type*} {m : ℕ} (F1 F2 : Set (X → ℝ))
    (hF1 : F1.Nonempty) (hF2 : F2.Nonempty) (M : ℝ)
    (hb1 : ∀ f ∈ F1, ∀ x, |f x| ≤ M) (hb2 : ∀ g ∈ F2, ∀ x, |g x| ≤ M) (S : Fin m → X) :
    EmpiricalRademacherComplexity (Set.image2 (fun f g : X → ℝ => fun x => max (f x) (g x)) F1 F2) S
      ≤ EmpiricalRademacherComplexity F1 S + EmpiricalRademacherComplexity F2 S := by
  set A : Set (X → ℝ) := Set.image2 (fun f g : X → ℝ => fun x => f x + g x) F1 F2 with hA
  set B : Set (X → ℝ) := Set.image2 (fun f g : X → ℝ => fun x => |f x - g x|) F1 F2 with hB
  set A' : Set (X → ℝ) := (fun g : X → ℝ => fun z => (1 / 2 : ℝ) * g z) '' A with hA'
  set B' : Set (X → ℝ) := (fun g : X → ℝ => fun z => (1 / 2 : ℝ) * g z) '' B with hB'
  have hAle := erc_add_le F1 F2 hF1 hF2 S M (fun f hf i => hb1 f hf _) (fun g hg i => hb2 g hg _)
  have hBle := erc_abs_sub_le F1 F2 hF1 hF2 M hb1 hb2 S
  have hA'b : ∀ g ∈ A', ∀ i, |g (S i)| ≤ M := by
    rintro _ ⟨_, ⟨f, hf, g, hg, rfl⟩, rfl⟩ i
    have h1 := abs_le.1 (hb1 f hf (S i)); have h2 := abs_le.1 (hb2 g hg (S i))
    simp only; rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hB'b : ∀ g ∈ B', ∀ i, |g (S i)| ≤ M := by
    rintro _ ⟨_, ⟨f, hf, g, hg, rfl⟩, rfl⟩ i
    have h1 := abs_le.1 (hb1 f hf (S i)); have h2 := abs_le.1 (hb2 g hg (S i))
    simp only
    have h3 : |f (S i) - g (S i)| ≤ M + M := by
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [abs_mul, abs_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    linarith
  obtain ⟨f0, hf0⟩ := hF1
  obtain ⟨g0, hg0⟩ := hF2
  have hsub : Set.image2 (fun f g : X → ℝ => fun x => max (f x) (g x)) F1 F2 ⊆
      Set.image2 (fun f g : X → ℝ => fun x => f x + g x) A' B' := by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    refine ⟨_, ⟨_, ⟨f, hf, g, hg, rfl⟩, rfl⟩, _, ⟨_, ⟨f, hf, g, hg, rfl⟩, rfl⟩, ?_⟩
    funext x
    simp only
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
  have hmono := erc_mono _ _ hsub ⟨_, f0, hf0, g0, hg0, rfl⟩ S (M + M) (by
    rintro _ ⟨a, ha, b, hb, rfl⟩ i
    exact (abs_add_le _ _).trans (add_le_add (hA'b a ha i) (hB'b b hb i)))
  have hadd := erc_add_le A' B' ⟨_, _, ⟨f0, hf0, g0, hg0, rfl⟩, rfl⟩
    ⟨_, _, ⟨f0, hf0, g0, hg0, rfl⟩, rfl⟩ S M hA'b hB'b
  rw [hA', hB', erc_half, erc_half] at hadd
  calc _ ≤ _ := hmono
    _ ≤ _ := hadd
    _ ≤ (1 / 2 : ℝ) * (EmpiricalRademacherComplexity F1 S + EmpiricalRademacherComplexity F2 S)
        + (1 / 2 : ℝ) * (EmpiricalRademacherComplexity F1 S + EmpiricalRademacherComplexity F2 S) :=
        add_le_add (mul_le_mul_of_nonneg_left hAle (by norm_num))
          (mul_le_mul_of_nonneg_left hBle (by norm_num))
    _ = _ := by ring
