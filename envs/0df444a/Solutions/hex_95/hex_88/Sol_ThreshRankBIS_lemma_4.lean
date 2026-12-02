-- Prove2me | solution 1 for ThreshRankBIS.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:29:52.082192+00:00
-- url     : https://prove2.me/submissions/6a20cf96-9f79-4199-87c5-f8af61edc1ce

import Mathlib
import Definitions.hex_03.hex_6a.Def_ThreshRankBIS_closure
import Definitions.hex_69.hex_c5.Def_ThreshRankBIS_hardcoreZ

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

def rightPart {n : ℕ} (J : Finset (V n)) : Finset (Fin n) :=
  univ.filter (fun y => Sum.inr y ∈ J)

theorem card_mk {n : ℕ} (A B : Finset (Fin n)) : #(mk A B) = #A + #B := by
  unfold mk
  rw [card_union_of_disjoint]
  · simp
  · rw [disjoint_left]; intro v hv hv'
    simp only [mem_map] at hv hv'
    obtain ⟨a, _, rfl⟩ := hv
    obtain ⟨b, _, h⟩ := hv'
    simp at h

theorem mk_leftPart_rightPart {n : ℕ} (J : Finset (V n)) : mk (leftPart J) (rightPart J) = J := by
  ext v; rcases v with x | y <;> simp [mk, leftPart, rightPart]

theorem leftPart_mk {n : ℕ} (A B : Finset (Fin n)) : leftPart (mk A B) = A := by
  ext x; simp [mk, leftPart]

theorem rightPart_mk {n : ℕ} (A B : Finset (Fin n)) : rightPart (mk A B) = B := by
  ext x; simp [mk, rightPart]

theorem mem_nbhd {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (y : Fin n) :
    y ∈ nbhd E A ↔ ∃ x ∈ A, E x y = true := by simp [nbhd]

theorem indep_mk_iff {n : ℕ} (E : Fin n → Fin n → Bool) (A B : Finset (Fin n)) :
    IsIndep E (mk A B) ↔ B ⊆ univ \ nbhd E A := by
  rw [isIndep_iff]
  constructor
  · intro h y hy
    simp only [mem_sdiff, mem_univ, true_and, mem_nbhd]
    rintro ⟨x, hx, hE⟩
    have := h x y (by simp [mk, hx]) (by simp [mk, hy]); simp_all
  · intro h x y hx hy
    have hy' := h (by simpa [mk] using hy)
    simp only [mem_sdiff, mem_univ, true_and, mem_nbhd, not_exists, not_and] at hy'
    have hx' : x ∈ A := by simpa [mk] using hx
    simpa using hy' x hx'

theorem lemma_4 {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d)
    (hd : 1 ≤ d) (hn : 0 < n) (lam : ℝ) (hlam : 0 < lam) :
    hardcoreZ E lam = ∑ A : Finset (Fin n), lam ^ #A * (1 + lam) ^ (n - #(nbhd E A)) := by
  classical
  unfold hardcoreZ
  have h1 : ∑ I ∈ univ.filter (fun I : Finset (V n) => IsIndep E I), lam ^ #I =
      ∑ p ∈ (univ : Finset (Finset (Fin n))).sigma (fun A => (univ \ nbhd E A).powerset),
        lam ^ (#p.1 + #p.2) := by
    refine Finset.sum_bij' (fun I _ => ⟨leftPart I, rightPart I⟩) (fun p _ => mk p.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      simp only [mem_filter, mem_univ, true_and] at hI
      simp only [mem_sigma, mem_univ, mem_powerset, true_and]
      rw [← indep_mk_iff, mk_leftPart_rightPart]; exact hI
    · rintro ⟨A, B⟩ hp
      simp only [mem_sigma, mem_univ, mem_powerset, true_and] at hp
      simp only [mem_filter, mem_univ, true_and]
      exact (indep_mk_iff E A B).2 hp
    · intro I _; exact mk_leftPart_rightPart I
    · rintro ⟨A, B⟩ _; simp [leftPart_mk, rightPart_mk]
    · intro I _
      rw [← card_mk, mk_leftPart_rightPart]
  rw [h1, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun A _ => ?_
  have := Finset.sum_pow_mul_eq_add_pow lam 1 (univ \ nbhd E A)
  have hc : #(univ \ nbhd E A) = n - #(nbhd E A) := by
    rw [card_sdiff_of_subset (subset_univ _)]; simp
  rw [hc] at this
  rw [add_comm 1 lam, ← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp [pow_add]

end ThreshRankBIS.Dev.L4
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS

theorem chk_lemma_4 {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d)
    (hd : 1 ≤ d) (hn : 0 < n) (lam : ℝ) (hlam : 0 < lam) :
    hardcoreZ E lam = ∑ A : Finset (Fin n), lam ^ #A * (1 + lam) ^ (n - #(nbhd E A)) :=
  Dev.L4.lemma_4 E hreg hd hn lam hlam

end ThreshRankBIS
end

theorem solution : type_of% @ThreshRankBIS.chk_lemma_4 := @ThreshRankBIS.chk_lemma_4
