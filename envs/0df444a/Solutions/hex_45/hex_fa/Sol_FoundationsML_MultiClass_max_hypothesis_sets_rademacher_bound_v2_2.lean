-- Prove2me | solution 2 for FoundationsML.MultiClass.max_hypothesis_sets_rademacher_bound_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:56:32.596471+00:00
-- url     : https://prove2.me/submissions/bd20d5b4-53d1-453d-8634-a1505370adc8

import Theorems.hex_a7.hex_a5.Thm_FoundationsML_MultiClass_erc_max_two_le
import Definitions.hex_73.hex_16.Def_FoundationsML_MultiClass_MaxFamily

open FoundationsML.MultiClass

namespace L91Rec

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

lemma sgn_sum_zero {m : ℕ} (i : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) = 0 := by
  have h : ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) =
      ∑ σ : Fin m → Bool, (if (fun j => !σ j) i then (1 : ℝ) else -1) :=
    (Fintype.sum_bijective (fun σ j => !σ j)
      (Function.Involutive.bijective fun σ => funext fun j => Bool.not_not _) _ _
      fun _ => rfl).symm
  have h2 : ∀ σ : Fin m → Bool, (if (fun j => !σ j) i then (1 : ℝ) else -1) =
      -(if σ i then (1 : ℝ) else -1) := by
    intro σ; cases hσ : σ i <;> simp [hσ]
  simp only [h2, Finset.sum_neg_distrib] at h
  linarith

/-- the empirical Rademacher average of a nonempty bounded family is nonnegative -/
lemma rad_avg_nonneg {P : Type*} {m : ℕ} (Θ : Set P) (hne : Θ.Nonempty) (a : P → Fin m → ℝ)
    (C : ℝ) (hC : ∀ p ∈ Θ, ∀ i, |a p i| ≤ C) :
    0 ≤ (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
      sSup ((fun p => (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * a p i) '' Θ) := by
  obtain ⟨p0, hp0⟩ := hne
  apply mul_nonneg (by positivity)
  have hbdd : ∀ σ : Fin m → Bool, BddAbove ((fun p => (1 / (m : ℝ)) *
      ∑ i, (if σ i then (1 : ℝ) else -1) * a p i) '' Θ) := by
    intro σ
    refine ⟨(1 / (m : ℝ)) * ∑ _i : Fin m, C, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    have := hC p hp i
    split_ifs
    · linarith [le_abs_self (a p i)]
    · linarith [neg_abs_le (a p i)]
  calc (0 : ℝ) = ∑ σ : Fin m → Bool, (1 / (m : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * a p0 i := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [← Finset.sum_mul, sgn_sum_zero, zero_mul, Finset.sum_const_zero, mul_zero]
    _ ≤ _ := Finset.sum_le_sum fun σ _ => le_csSup (hbdd σ) ⟨p0, hp0, rfl⟩


lemma erc_nonneg {Z : Type*} {m : ℕ} (G : Set (Z → ℝ)) (S : Fin m → Z) (M : ℝ)
    (hb : ∀ g ∈ G, ∀ i, |g (S i)| ≤ M) : 0 ≤ EmpiricalRademacherComplexity G S := by
  rcases G.eq_empty_or_nonempty with hG | hG
  · subst hG; simp [EmpiricalRademacherComplexity]
  · exact rad_avg_nonneg G hG (fun g i => g (S i)) M hb

/-- maxima over a nonempty finset of labels -/
def Mx {X ι : Type*} (F : ι → Set (X → ℝ)) (s : Finset ι) (hs : s.Nonempty) : Set (X → ℝ) :=
  {g | ∃ h : ι → (X → ℝ), (∀ j, h j ∈ F j) ∧ g = fun x => s.sup' hs (fun j => h j x)}

lemma abs_sup'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (u : ι → ℝ) (M : ℝ)
    (hu : ∀ j, |u j| ≤ M) : |s.sup' hs u| ≤ M := by
  rw [abs_le]
  obtain ⟨j0, hj0⟩ := hs
  constructor
  · exact le_trans (abs_le.1 (hu j0)).1 (Finset.le_sup' u hj0)
  · exact Finset.sup'_le _ _ (fun j _ => (abs_le.1 (hu j)).2)

end L91Rec

open L91Rec in
theorem solution
    {X ι : Type*} [Fintype ι] [Nonempty ι] (F : ι → Set (X → ℝ))
    (hFb : ∃ a b : ℝ, ∀ j, ∀ g ∈ F j, ∀ x, g x ∈ Set.Icc a b)
    (m : ℕ) (S : Fin m → X) :
    EmpiricalRademacherComplexity (MaxFamily F) S ≤
      ∑ j, EmpiricalRademacherComplexity (F j) S := by
  classical
  obtain ⟨a, b, hab⟩ := hFb
  set M : ℝ := max |a| |b| with hM
  have hFM : ∀ j, ∀ g ∈ F j, ∀ x, |g x| ≤ M := by
    intro j g hg x
    have h := hab j g hg x
    rw [abs_le]; constructor
    · have : -M ≤ a := by
        have := le_max_left |a| |b|; have := neg_abs_le a; linarith
      linarith [h.1]
    · have : b ≤ M := by
        have := le_max_right |a| |b|; have := le_abs_self b; linarith
      linarith [h.2]
  have hRnn : ∀ j, 0 ≤ EmpiricalRademacherComplexity (F j) S :=
    fun j => erc_nonneg _ S M (fun g hg i => hFM j g hg _)
  by_cases hall : ∀ j, (F j).Nonempty
  swap
  · push_neg at hall
    obtain ⟨j0, hj0⟩ := hall
    have hE : MaxFamily F = ∅ := by
      ext g; simp only [MaxFamily, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, hh, -⟩
      have := hh j0; rw [hj0] at this; exact this
    rw [hE]
    have : EmpiricalRademacherComplexity (∅ : Set (X → ℝ)) S = 0 := by
      simp [EmpiricalRademacherComplexity]
    rw [this]
    exact Finset.sum_nonneg fun j _ => hRnn j
  choose c hc using hall
  have hMxb : ∀ (s : Finset ι) (hs : s.Nonempty), ∀ g ∈ Mx F s hs, ∀ x, |g x| ≤ M := by
    rintro s hs _ ⟨h, hh, rfl⟩ x
    exact abs_sup'_le s hs _ M (fun j => hFM j (h j) (hh j) x)
  have hMxne : ∀ (s : Finset ι) (hs : s.Nonempty), (Mx F s hs).Nonempty :=
    fun s hs => ⟨_, c, hc, rfl⟩
  have key : ∀ (s : Finset ι) (hs : s.Nonempty),
      EmpiricalRademacherComplexity (Mx F s hs) S ≤ ∑ j ∈ s, EmpiricalRademacherComplexity (F j) S := by
    intro s hs
    refine Finset.Nonempty.cons_induction (motive := fun s hs =>
      EmpiricalRademacherComplexity (Mx F s hs) S ≤ ∑ j ∈ s, EmpiricalRademacherComplexity (F j) S)
      ?_ ?_ hs
    · intro j
      have hEq : Mx F {j} (Finset.singleton_nonempty j) = F j := by
        ext g; constructor
        · rintro ⟨h, hh, rfl⟩
          simp only [Finset.sup'_singleton]
          exact hh j
        · intro hg
          refine ⟨fun i => if i = j then g else c i, fun i => ?_, ?_⟩
          · by_cases hi : i = j
            · subst hi; simpa using hg
            · simpa [hi] using hc i
          · funext x; simp
      rw [hEq, Finset.sum_singleton]
    · intro j s hjs hs ih
      have hsub : Mx F (Finset.cons j s hjs) (Finset.cons_nonempty hjs) ⊆
          Set.image2 (fun f g : X → ℝ => fun x => max (f x) (g x)) (F j) (Mx F s hs) := by
        rintro _ ⟨h, hh, rfl⟩
        refine ⟨h j, hh j, _, ⟨h, hh, rfl⟩, ?_⟩
        funext x
        show max (h j x) (s.sup' hs fun j => h j x) = (Finset.cons j s hjs).sup' _ fun j => h j x
        rw [Finset.sup'_cons]
      have h2 := erc_max_two_le (F j) (Mx F s hs) ⟨c j, hc j⟩ (hMxne s hs) M (hFM j)
        (hMxb s hs) S
      have hmono := erc_mono _ _ hsub (hMxne _ _) S M (by
        rintro _ ⟨f, hf, g, hg, rfl⟩ i
        simp only
        rw [abs_le]
        have h1 := abs_le.1 (hFM j f hf (S i)); have h3 := abs_le.1 (hMxb s hs g hg (S i))
        constructor
        · exact le_trans h1.1 (le_max_left _ _)
        · exact max_le h1.2 h3.2)
      rw [Finset.sum_cons]
      linarith
  have hMF : MaxFamily F = Mx F Finset.univ Finset.univ_nonempty := by
    ext g; constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h, hh, by funext x; rw [Finset.sup'_univ_eq_ciSup]⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h, hh, by funext x; rw [Finset.sup'_univ_eq_ciSup]⟩
  rw [hMF]
  exact key _ _
