-- Prove2me | solution 1 for MultidimBFM.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:29:35.202528+00:00
-- url     : https://prove2.me/submissions/d8e8e724-c95e-4d68-96b8-c0413b7dd3d0

import Mathlib
import Definitions.hex_ba.hex_39.Def_MultidimBFM_Setting

open MultidimBFM Finset

theorem L45_sub {n : ℕ} (g : Finset (Fin n) → ℝ) (hg0 : g ∅ = 0) (hsub : IsSubadditive g)
    (Val : ℝ) (hVal0 : 0 ≤ Val) (S : Finset (Fin n)) (θ : ℝ) (hθ : ∀ e ∈ S, g {e} ≤ θ) :
    ∀ X, X ⊆ S → Val < g X → ∃ T ⊆ X, g T ≤ Val ∧ Val - θ < g T := by
  intro X
  induction X using Finset.induction_on with
  | empty => intro _ h; rw [hg0] at h; linarith
  | insert a Y ha ih =>
    intro hX h
    have hYS : Y ⊆ S := (Finset.subset_insert a Y).trans hX
    by_cases hY : g Y ≤ Val
    · refine ⟨Y, Finset.subset_insert a Y, hY, ?_⟩
      have h1 : g (insert a Y) ≤ g {a} + g Y := by rw [Finset.insert_eq]; exact hsub _ _
      have h2 := hθ a (hX (Finset.mem_insert_self a Y))
      linarith
    · obtain ⟨T, hT, h1, h2⟩ := ih hYS (lt_of_not_ge hY)
      exact ⟨T, hT.trans (Finset.subset_insert a Y), h1, h2⟩

theorem L45_zero {n : ℕ} (g : Finset (Fin n) → ℝ) (hg0 : g ∅ = 0) (hsub : IsSubadditive g)
    (S : Finset (Fin n)) (hθ : ∀ e ∈ S, g {e} ≤ 0) : ∀ X, X ⊆ S → g X ≤ 0 := by
  intro X
  induction X using Finset.induction_on with
  | empty => intro _; rw [hg0]
  | insert a Y ha ih =>
    intro hX
    have hYS : Y ⊆ S := (Finset.subset_insert a Y).trans hX
    have h1 : g (insert a Y) ≤ g {a} + g Y := by rw [Finset.insert_eq]; exact hsub _ _
    have h2 := hθ a (hX (Finset.mem_insert_self a Y))
    have h3 := ih hYS
    linarith

theorem L45_le_fmax {α : Type*} (F : Finset α) (f : α → ℝ) (e : α) (he : e ∈ F) :
    f e ≤ fmax F f := by
  unfold fmax; rw [dif_pos ⟨e, he⟩]; exact Finset.le_sup' f he

theorem L45_fmax_nonneg {α : Type*} (F : Finset α) (f : α → ℝ) (hf : ∀ e, 0 ≤ f e) :
    0 ≤ fmax F f := by
  unfold fmax
  split_ifs with h
  · obtain ⟨e, he⟩ := h; exact (hf e).trans (Finset.le_sup' f he)
  · exact le_refl _

theorem L45_vM_le {n k : ℕ} (owner : Fin n → Fin k) (g : Finset (Fin n) → ℝ)
    (S : Finset (Fin n)) (i : Fin k) : vMinusOne owner g S ≤ g (S \ G owner i) := by
  unfold vMinusOne fmin
  rw [dif_pos ⟨i, mem_univ i⟩]
  exact Finset.inf'_le _ (mem_univ i)

theorem L45_tc_mono {n k : ℕ} (owner : Fin n → Fin k) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (S T : Finset (Fin n)) (h : S ⊆ T) :
    totalCost owner c S ≤ totalCost owner c T := by
  unfold totalCost
  apply Finset.sum_le_sum
  intro i _
  exact (hc i).2.2 _ _ (Finset.inter_subset_inter h (subset_refl _))

theorem L45_tc_empty {n k : ℕ} (owner : Fin n → Fin k) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) : totalCost owner c ∅ = 0 := by
  unfold totalCost
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.empty_inter]; exact (hc i).2.1

theorem L45_tc_split {n k : ℕ} (owner : Fin n → Fin k) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (S : Finset (Fin n)) (j : ℕ) :
    totalCost owner c S = totalCost owner c (S.filter (fun e => (owner e : ℕ) < j)) +
      totalCost owner c (S.filter (fun e => ¬ (owner e : ℕ) < j)) := by
  unfold totalCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (i : ℕ) < j
  · have e1 : S.filter (fun e => (owner e : ℕ) < j) ∩ G owner i = S ∩ G owner i := by
      ext e
      simp only [mem_inter, mem_filter, G, mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact hi⟩, h3⟩
    have e2 : S.filter (fun e => ¬ (owner e : ℕ) < j) ∩ G owner i = ∅ := by
      ext e
      simp only [mem_inter, mem_filter, G, mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, h2⟩, h3⟩; exact h2 (by rw [h3]; exact hi)
    rw [e1, e2, (hc i).2.1, add_zero]
  · have e1 : S.filter (fun e => ¬ (owner e : ℕ) < j) ∩ G owner i = S ∩ G owner i := by
      ext e
      simp only [mem_inter, mem_filter, G, mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact hi⟩, h3⟩
    have e2 : S.filter (fun e => (owner e : ℕ) < j) ∩ G owner i = ∅ := by
      ext e
      simp only [mem_inter, mem_filter, G, mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, h2⟩, h3⟩; exact hi (by rw [← h3]; exact h2)
    rw [e1, e2, (hc i).2.1, zero_add]

theorem L45_split_G {n k : ℕ} (owner : Fin n → Fin k) (S : Finset (Fin n)) (l : ℕ) (hl : l < k) :
    S \ G owner ⟨l, hl⟩ = S.filter (fun e => (owner e : ℕ) < l) ∪
      S.filter (fun e => ¬ (owner e : ℕ) < l + 1) := by
  ext e
  simp only [mem_sdiff, mem_union, mem_filter, G, mem_univ, true_and, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h3 : (owner e : ℕ) < l
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩

theorem solution {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (B : ℝ) (g : Finset (Fin n) → ℝ)
    (hg0 : g ∅ = 0) (hgnn : ∀ S, 0 ≤ g S) (hsub : IsSubadditive g)
    (Val : ℝ) (hVal0 : 0 ≤ Val) (S : Finset (Fin n))
    (hVal : 0 < Val ∨ 0 < fmax S (fun e => g {e})) (hS : totalCost owner c S ≤ B) :
    ∃ T ⊆ S, totalCost owner c T ≤ B / 2 ∧
      min (vMinusOne owner g S - Val) (Val - fmax S (fun e => g {e})) < g T ∧ g T ≤ Val := by
  set θ := fmax S (fun e => g {e}) with hθdef
  set m := min (vMinusOne owner g S - Val) (Val - θ) with hmdef
  have hθe : ∀ e ∈ S, g {e} ≤ θ := fun e he => L45_le_fmax S (fun e => g {e}) e he
  have hθ0 : 0 ≤ θ := L45_fmax_nonneg S _ (fun e => hgnn _)
  have hm1 : m ≤ vMinusOne owner g S - Val := min_le_left _ _
  have hm2 : m ≤ Val - θ := min_le_right _ _
  have hc0 := L45_tc_empty owner c hc
  have hB : 0 ≤ B := by
    have := L45_tc_mono owner c hc ∅ S (Finset.empty_subset _); linarith
  -- reduction
  suffices H : ∃ X ⊆ S, totalCost owner c X ≤ B / 2 ∧ m < g X by
    obtain ⟨X, hXS, hXc, hXg⟩ := H
    by_cases hX : g X ≤ Val
    · exact ⟨X, hXS, hXc, hXg, hX⟩
    · obtain ⟨T, hTX, h1, h2⟩ := L45_sub g hg0 hsub Val hVal0 S θ hθe X hXS (lt_of_not_ge hX)
      refine ⟨T, hTX.trans hXS, ?_, by linarith, h1⟩
      exact (L45_tc_mono owner c hc T X hTX).trans hXc
  rcases eq_or_lt_of_le hθ0 with hθz | hθp
  · -- θ = 0
    have hVp : 0 < Val := by
      rcases hVal with h | h
      · exact h
      · rw [← hθz] at h; exact absurd h (lt_irrefl _)
    have hz := L45_zero g hg0 hsub S (fun e he => by rw [hθz]; exact hθe e he)
    have h1 := L45_vM_le owner g S ⟨0, hk⟩
    have h2 := hz (S \ G owner ⟨0, hk⟩) Finset.sdiff_subset
    refine ⟨∅, Finset.empty_subset _, by rw [hc0]; linarith, ?_⟩
    rw [hg0]; linarith
  · -- θ > 0
    have key : ∀ l (hl : l < k),
        totalCost owner c (S.filter (fun e => (owner e : ℕ) < l)) ≤ B / 2 →
        totalCost owner c (S.filter (fun e => ¬ (owner e : ℕ) < l + 1)) ≤ B / 2 →
        ∃ X ⊆ S, totalCost owner c X ≤ B / 2 ∧ m < g X := by
      intro l hl h1 h2
      have hv := L45_vM_le owner g S ⟨l, hl⟩
      rw [L45_split_G owner S l hl] at hv
      have hs := hsub (S.filter (fun e => (owner e : ℕ) < l))
        (S.filter (fun e => ¬ (owner e : ℕ) < l + 1))
      by_cases hA : m < g (S.filter (fun e => (owner e : ℕ) < l))
      · exact ⟨_, Finset.filter_subset _ _, h1, hA⟩
      · refine ⟨_, Finset.filter_subset _ _, h2, ?_⟩
        push Not at hA
        linarith
    have hP0 : S.filter (fun e => (owner e : ℕ) < 0) = ∅ := by
      ext e; simp
    by_cases hex : ∃ j, j < k ∧ B / 2 < totalCost owner c (S.filter (fun e => (owner e : ℕ) < j + 1))
    · set l := Nat.find hex with hldef
      have hspec := Nat.find_spec hex
      rw [← hldef] at hspec
      apply key l hspec.1
      · rcases Nat.eq_zero_or_pos l with h0 | hpos
        · rw [h0, hP0, hc0]; linarith
        · have hmin := Nat.find_min hex (show l - 1 < Nat.find hex by omega)
          push Not at hmin
          have h' := hmin (by omega)
          rwa [Nat.sub_add_cancel hpos] at h'
      · have := L45_tc_split owner c hc S (l + 1)
        linarith [hspec.2]
    · push Not at hex
      have hPk : S.filter (fun e => (owner e : ℕ) < k - 1 + 1) = S := by
        apply Finset.filter_true_of_mem
        intro e _; have := (owner e).isLt; omega
      have hSc : totalCost owner c S ≤ B / 2 := by
        have := hex (k - 1) (by omega); rwa [hPk] at this
      apply key 0 hk
      · rw [hP0, hc0]; linarith
      · exact (L45_tc_mono owner c hc _ S (Finset.filter_subset _ _)).trans hSc
