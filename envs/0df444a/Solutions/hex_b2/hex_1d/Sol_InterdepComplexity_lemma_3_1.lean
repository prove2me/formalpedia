-- Prove2me | solution 1 for InterdepComplexity.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:00:34.787825+00:00
-- url     : https://prove2.me/submissions/ebf95ced-f645-494c-ad50-9334c5aadc72

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_cd.hex_ad.Def_InterdepComplexity_BinarySearch
import Theorems.hex_07.hex_a8.Thm_InterdepComplexity_lemma_3_1_candidates

namespace InterdepComplexity

theorem bsIdx_spec (Q : ℝ → Bool) (L : List ℝ) (j0 : ℕ) :
    ∀ d lo hi, hi - lo = d → lo ≤ j0 → j0 ≤ hi →
      (∀ i, lo ≤ i → i ≤ hi → (Q (L.getD i 0) = true ↔ j0 ≤ i)) →
      (bsIdx Q L lo hi).1 = j0 ∧ (bsIdx Q L lo hi).2 ≤ Nat.clog 2 (d + 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro lo hi hd hlo hhi hP
  rw [bsIdx]
  by_cases h : lo < hi
  · rw [if_pos h]
    have hclog : Nat.clog 2 (d + 1) = Nat.clog 2 ((d + 1 + 2 - 1) / 2) + 1 :=
      Nat.clog_of_two_le (by norm_num) (by omega)
    by_cases hq : Q (L.getD ((lo + hi) / 2) 0) = true
    · rw [if_pos hq]
      have hj : j0 ≤ (lo + hi) / 2 := (hP _ (by omega) (by omega)).1 hq
      obtain ⟨h1, h2⟩ := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) rfl hlo hj
        (fun i a b => hP i a (by omega))
      refine ⟨h1, ?_⟩
      have := Nat.clog_mono_right 2 (show (lo + hi) / 2 - lo + 1 ≤ (d + 1 + 2 - 1) / 2 by omega)
      simp only at h2 ⊢
      omega
    · rw [if_neg hq]
      have hj : (lo + hi) / 2 < j0 := by
        by_contra hc; exact hq ((hP _ (by omega) (by omega)).2 (by omega))
      obtain ⟨h1, h2⟩ := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi rfl
        (by omega) hhi (fun i a b => hP i (by omega) b)
      refine ⟨h1, ?_⟩
      have := Nat.clog_mono_right 2
        (show hi - ((lo + hi) / 2 + 1) + 1 ≤ (d + 1 + 2 - 1) / 2 by omega)
      simp only at h2 ⊢
      omega
  · rw [if_neg h]
    exact ⟨by omega, by simp⟩

theorem lemma_3_1' {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (ρ : Fin n → Profile n k → ℝ) (σ : SignalOrders n k)
    (Q : ℝ → Bool) (hQ : ∀ γ, Q γ = true ↔ optD ρ σ ≤ γ) :
    (bsearch Q (detCandidates ρ)).1 = optD ρ σ ∧
    (bsearch Q (detCandidates ρ)).2 ≤ Nat.clog 2 (n * k ^ n) ∧
    ∃ x ∈ detTruthful σ, ratioD ρ x = (bsearch Q (detCandidates ρ)).1 := by
  obtain ⟨x, hx, hrx, i, s, hopt⟩ := lemma_3_1_candidates hn hk ρ σ
  set L := detCandidates ρ with hL
  set t := optD ρ σ with ht
  have hsort : L.SortedLT := Finset.sortedLT_sort _
  have hmem : t ∈ L := by
    rw [hL, detCandidates, Finset.mem_sort, Finset.mem_image]
    exact ⟨(i, s), Finset.mem_univ _, hopt.symm⟩
  have hlen : L.length ≤ n * k ^ n := by
    rw [hL, detCandidates, Finset.length_sort]
    refine (Finset.card_image_le).trans ?_
    simp [Finset.card_univ, Fintype.card_prod]
  set j0 := L.idxOf t with hj0
  have hj0lt : j0 < L.length := List.idxOf_lt_length_iff.2 hmem
  have hget : L.getD j0 0 = t := by
    rw [List.getD_eq_getElem _ _ hj0lt]; exact List.getElem_idxOf hj0lt
  have hmono := hsort.strictMono_get
  have hP : ∀ i', 0 ≤ i' → i' ≤ L.length - 1 → (Q (L.getD i' 0) = true ↔ j0 ≤ i') := by
    intro i' _ hi'
    have hi'' : i' < L.length := by omega
    rw [hQ, ← hget, List.getD_eq_getElem _ _ hi'', List.getD_eq_getElem _ _ hj0lt]
    have := hmono.le_iff_le (a := ⟨j0, hj0lt⟩) (b := ⟨i', hi''⟩)
    simp only [List.get_eq_getElem] at this
    rw [this, Fin.mk_le_mk]
  obtain ⟨h1, h2⟩ := bsIdx_spec Q L j0 (L.length - 1) 0 (L.length - 1) (by omega) (by omega)
    (by omega) hP
  have hres : (bsearch Q L).1 = t := by
    simp only [bsearch]; rw [h1, hget]
  refine ⟨hres, ?_, ⟨x, hx, by rw [hres, hrx]⟩⟩
  simp only [bsearch]
  refine h2.trans (Nat.clog_mono_right 2 ?_)
  omega

end InterdepComplexity

open InterdepComplexity in
theorem solution {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (ρ : Fin n → Profile n k → ℝ) (σ : SignalOrders n k)
    (Q : ℝ → Bool) (hQ : ∀ γ, Q γ = true ↔ optD ρ σ ≤ γ) :
    (bsearch Q (detCandidates ρ)).1 = optD ρ σ ∧
    (bsearch Q (detCandidates ρ)).2 ≤ Nat.clog 2 (n * k ^ n) ∧
    ∃ x ∈ detTruthful σ, ratioD ρ x = (bsearch Q (detCandidates ρ)).1 :=
  InterdepComplexity.lemma_3_1' hn hk ρ σ Q hQ
