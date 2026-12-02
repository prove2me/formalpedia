-- Prove2me | solution 1 for ThreshRankBIS.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:33:45.533965+00:00
-- url     : https://prove2.me/submissions/15992e4f-b493-470d-8d92-b6d9a2fb4494

import Mathlib
import Definitions.hex_03.hex_6a.Def_ThreshRankBIS_closure
import Definitions.hex_69.hex_c5.Def_ThreshRankBIS_hardcoreZ
import Definitions.hex_c3.hex_c2.Def_ThreshRankBIS_thresholdRank
import Definitions.hex_a3.hex_c9.Def_ThreshRankBIS_SatisfiesEq7
import Definitions.hex_04.hex_35.Def_ThreshRankBIS_mWeight
import Definitions.hex_ca.hex_fd.Def_ThreshRankBIS_unionTrial

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Basic

theorem adj_iff {n : ℕ} (E : Fin n → Fin n → Bool) (u v : V n) :
    (HiddenPartition.bip E).Adj u v ↔
      (∃ x y, u = Sum.inl x ∧ v = Sum.inr y ∧ E x y = true) ∨
      (∃ x y, v = Sum.inl x ∧ u = Sum.inr y ∧ E x y = true) := by
  unfold HiddenPartition.bip
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (⟨x, y, h1, h2, h3⟩ | ⟨x, y, h1, h2, h3⟩)
    · refine ⟨?_, Or.inl ⟨x, y, h1, h2, h3⟩⟩
      subst h1; subst h2; simp
    · refine ⟨?_, Or.inr ⟨x, y, h1, h2, h3⟩⟩
      subst h1; subst h2; simp

theorem isIndep_iff {n : ℕ} (E : Fin n → Fin n → Bool) (I : Finset (V n)) :
    IsIndep E I ↔ ∀ x y, Sum.inl x ∈ I → Sum.inr y ∈ I → E x y = false := by
  unfold IsIndep
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h x y hx hy
    by_contra hE
    have hE' : E x y = true := by simpa using hE
    have := @h (Sum.inl x) (by simpa using hx) (Sum.inr y) (by simpa using hy) (by simp)
    exact this ((adj_iff E _ _).2 (Or.inl ⟨x, y, rfl, rfl, hE'⟩))
  · intro h u hu v hv _ hadj
    rw [adj_iff] at hadj
    rcases hadj with ⟨x, y, rfl, rfl, hE⟩ | ⟨x, y, rfl, rfl, hE⟩
    · have := h x y (by simpa using hu) (by simpa using hv); simp_all
    · have := h x y (by simpa using hv) (by simpa using hu); simp_all

end ThreshRankBIS.Dev.Basic
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.L4
open ThreshRankBIS ThreshRankBIS.Dev.Basic

/-- assemble a vertex set from its two sides -/
def mk {n : ℕ} (A B : Finset (Fin n)) : Finset (V n) :=
  A.map Function.Embedding.inl ∪ B.map Function.Embedding.inr

theorem card_mk {n : ℕ} (A B : Finset (Fin n)) : #(mk A B) = #A + #B := by
  unfold mk
  rw [card_union_of_disjoint]
  · simp
  · rw [disjoint_left]; intro v hv hv'
    simp only [mem_map] at hv hv'
    obtain ⟨a, _, rfl⟩ := hv
    obtain ⟨b, _, h⟩ := hv'
    simp at h

theorem mem_nbhd {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (y : Fin n) :
    y ∈ nbhd E A ↔ ∃ x ∈ A, E x y = true := by simp [nbhd]

end ThreshRankBIS.Dev.L4
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Comb
open ThreshRankBIS ThreshRankBIS.Dev.Basic

theorem mem_closure {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (x : Fin n) :
    x ∈ closure E A ↔ ∀ y, E x y = true → y ∈ nbhd E A := by
  simp only [closure, nbhd, mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left,
    subset_iff]

theorem subset_closure {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    A ⊆ closure E A := by
  intro x hx
  rw [mem_closure]
  intro y hy
  rw [L4.mem_nbhd]; exact ⟨x, hx, hy⟩

theorem mem_mk_inl {n : ℕ} (A B : Finset (Fin n)) (x : Fin n) : (Sum.inl x : V n) ∈ L4.mk A B ↔ x ∈ A := by
  simp [L4.mk]

theorem mem_mk_inr {n : ℕ} (A B : Finset (Fin n)) (y : Fin n) : (Sum.inr y : V n) ∈ L4.mk A B ↔ y ∈ B := by
  simp [L4.mk]

theorem MA_eq_mk {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    MA E A = L4.mk (closure E A) (univ \ nbhd E A) := rfl

theorem mem_MA_inl {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (x : Fin n) :
    (Sum.inl x : V n) ∈ MA E A ↔ x ∈ closure E A := by rw [MA_eq_mk, mem_mk_inl]

theorem mem_MA_inr {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (y : Fin n) :
    (Sum.inr y : V n) ∈ MA E A ↔ y ∉ nbhd E A := by rw [MA_eq_mk, mem_mk_inr]; simp

theorem MA_indep {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) : IsIndep E (MA E A) := by
  rw [isIndep_iff]
  intro x y hx hy
  rw [mem_MA_inl, mem_closure] at hx
  rw [mem_MA_inr] at hy
  by_contra h
  exact hy (hx y (by simpa using h))

theorem card_MA {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    (#(MA E A) : ℤ) = (n : ℤ) - deficit E A := by
  rw [MA_eq_mk, L4.card_mk, card_sdiff_of_subset (subset_univ _)]
  have : #(nbhd E A) ≤ n := by simpa using card_le_univ (nbhd E A)
  unfold deficit
  simp only [card_univ, Fintype.card_fin]
  push_cast [Nat.cast_sub this]; ring

theorem indep_subset_MA {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (J : Finset (V n))
    (hJ : IsIndep E J) (hA : leftPart J = A) : J ⊆ MA E A := by
  have h := (isIndep_iff E J).1 hJ
  intro v hv
  rcases v with x | y
  · have : x ∈ A := by rw [← hA]; simp [leftPart, hv]
    rw [mem_MA_inl]; exact subset_closure E A this
  · rw [mem_MA_inr, L4.mem_nbhd]
    rintro ⟨x, hx, hE⟩
    have hxJ : Sum.inl x ∈ J := by
      have : x ∈ leftPart J := by rw [hA]; exact hx
      simpa [leftPart] using this
    have := h x y hxJ hv; simp_all

theorem indep_mono {n : ℕ} (E : Fin n → Fin n → Bool) {I J : Finset (V n)} (h : J ⊆ I)
    (hI : IsIndep E I) : IsIndep E J := by
  rw [isIndep_iff] at *
  intro x y hx hy; exact hI x y (h hx) (h hy)

theorem MA_maximal {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) : IsMaxIndep E (MA E A) := by
  refine ⟨MA_indep E A, ?_⟩
  intro v hv hind
  rw [isIndep_iff] at hind
  rcases v with x | y
  · have hx : x ∉ closure E A := by rwa [← mem_MA_inl E A x]
    rw [mem_closure] at hx
    push_neg at hx
    obtain ⟨y, hE, hy⟩ := hx
    have := hind x y (by simp) (by simp [mem_MA_inr, hy])
    simp_all
  · have hy : y ∈ nbhd E A := by
      by_contra h; exact hv ((mem_MA_inr E A y).2 h)
    rw [L4.mem_nbhd] at hy
    obtain ⟨x, hx, hE⟩ := hy
    have := hind x y (by simp [mem_MA_inl, subset_closure E A hx]) (by simp)
    simp_all

end ThreshRankBIS.Dev.Comb
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Rec
open ThreshRankBIS ThreshRankBIS.Dev.Basic ThreshRankBIS.Dev.Comb

theorem mem_unionFamily {n : ℕ} {M : ℕ} (L : Fin M → Finset (V n)) (J : Finset (V n)) :
    J ∈ unionFamily L ↔ ∃ j, J ⊆ L j := by
  simp [unionFamily]

theorem lemma_8 {n d : ℕ} (E : Fin n → Fin n → Bool) (T : ℕ) {M : ℕ} (L : Fin M → Finset (V n))
    (hind : ∀ j, IsIndep E (L j))
    (hcov : ∀ I : Finset (V n), IsMaxIndep E I → (n : ℤ) - T + 1 ≤ #I → ∃ j, L j = I)
    (lam : ℝ) (hlam : 0 < lam) :
    (∀ J : Finset (V n), IsIndep E J → deficit E (leftPart J) < T → J ∈ unionFamily L) ∧
      0 ≤ hardcoreZ E lam - unionWeight L lam ∧
      hardcoreZ E lam - unionWeight L lam ≤ Ztail E T lam := by
  classical
  have h1 : ∀ J : Finset (V n), IsIndep E J → deficit E (leftPart J) < T → J ∈ unionFamily L := by
    intro J hJ hdef
    rw [mem_unionFamily]
    have hmax := MA_maximal E (leftPart J)
    have hc := card_MA E (leftPart J)
    obtain ⟨j, hj⟩ := hcov _ hmax (by omega)
    exact ⟨j, hj ▸ indep_subset_MA E _ J hJ rfl⟩
  refine ⟨h1, ?_⟩
  unfold hardcoreZ unionWeight Ztail
  have hsub : unionFamily L ⊆ univ.filter (fun I : Finset (V n) => IsIndep E I) := by
    intro J hJ
    rw [mem_unionFamily] at hJ
    obtain ⟨j, hj⟩ := hJ
    simp only [mem_filter, mem_univ, true_and]
    exact indep_mono E hj (hind j)
  have hdiff := Finset.sum_sdiff (f := fun J : Finset (V n) => lam ^ #J) hsub
  have hnn : ∀ J : Finset (V n), 0 ≤ lam ^ #J := fun J => by positivity
  constructor
  · have := Finset.sum_nonneg (s := (univ.filter (fun I : Finset (V n) => IsIndep E I)) \ unionFamily L)
      (f := fun J : Finset (V n) => lam ^ #J) (fun J _ => hnn J)
    linarith
  · have hle : ∑ J ∈ (univ.filter (fun I : Finset (V n) => IsIndep E I)) \ unionFamily L, lam ^ #J ≤
        ∑ J ∈ univ.filter (fun J : Finset (V n) => IsIndep E J ∧ (T : ℤ) ≤ deficit E (leftPart J)), lam ^ #J := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro J hJ
        simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hJ ⊢
        refine ⟨hJ.1, ?_⟩
        by_contra hlt
        exact hJ.2 (h1 J hJ.1 (not_le.1 hlt))
      · intro J _ _; exact hnn J
    linarith

end ThreshRankBIS.Dev.Rec
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS

theorem chk_lemma_8 {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d)
    (hd : 1 ≤ d) (hn : 0 < n) (T : ℕ) (hT : 1 ≤ T) {M : ℕ} (L : Fin M → Finset (V n)) (hind : ∀ j, IsIndep E (L j))
    (hcov : ∀ I : Finset (V n), IsMaxIndep E I → (n : ℤ) - T + 1 ≤ #I → ∃ j, L j = I)
    (lam : ℝ) (hlam : 0 < lam) :
    (∀ J : Finset (V n), IsIndep E J → deficit E (leftPart J) < T → J ∈ unionFamily L) ∧
      0 ≤ hardcoreZ E lam - unionWeight L lam ∧
      hardcoreZ E lam - unionWeight L lam ≤ Ztail E T lam :=
  Dev.Rec.lemma_8 (d := d) E T L hind hcov lam hlam

end ThreshRankBIS
end

theorem solution : type_of% @ThreshRankBIS.chk_lemma_8 := @ThreshRankBIS.chk_lemma_8
