-- Prove2me | solution 1 for CatalyticMatching.General.perfect_matching_in_clp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:44:55.078302+00:00
-- url     : https://prove2.me/submissions/ec354e31-6d07-47f8-ae88-e6f4b6d2ba9b

import Theorems.hex_42.hex_82.Thm_CatalyticMatching_General_maximum_matching_in_clp

namespace PMReductionAux
open CatalyticMatching.General

theorem graphBits_get_lt {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (hk : k < n) :
    (graphBits G)[k]? = some true := by
  unfold graphBits
  rw [List.append_assoc, List.getElem?_append_left (by simp; omega)]
  simp [hk]

theorem graphBits_get_n {n : ℕ} (G : SimpleGraph (Fin n)) :
    (graphBits G)[n]? = some false := by
  unfold graphBits
  rw [List.append_assoc, List.getElem?_append_right (by simp)]
  simp

theorem mem_vertexPairs {n : ℕ} (i j : Fin n) : (i, j) ∈ vertexPairs n := by
  simp [vertexPairs]

theorem graphBits_inj {n m : ℕ} (G : SimpleGraph (Fin n)) (G' : SimpleGraph (Fin m))
    (h : graphBits G = graphBits G') :
    (⟨n, G⟩ : Σ k, SimpleGraph (Fin k)) = ⟨m, G'⟩ := by
  classical
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | heq | hgt
    · have h1 := graphBits_get_n G
      rw [h, graphBits_get_lt G' n hlt] at h1
      simp at h1
    · exact heq
    · have h1 := graphBits_get_n G'
      rw [← h, graphBits_get_lt G m hgt] at h1
      simp at h1
  subst hnm
  have hG : G = G' := by
    have h2 := h
    unfold graphBits at h2
    have h3 := List.append_cancel_left h2
    rw [List.map_inj_left] at h3
    ext i j
    have := h3 (i, j) (mem_vertexPairs i j)
    simpa using this
  subst hG
  rfl

theorem edge_card {n : ℕ} {G : SimpleGraph (Fin n)} (e : G.edgeSet) :
    (Finset.univ.filter (fun v : Fin n => v ∈ (e : Sym2 (Fin n)))).card = 2 := by
  classical
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp he)
    have : Finset.univ.filter (fun v : Fin n => v ∈ (s(a, b) : Sym2 (Fin n))) = {a, b} := by
      ext v; simp
    simp only [this]
    exact Finset.card_pair hab

theorem double_count {n : ℕ} {G : SimpleGraph (Fin n)} (M : Finset G.edgeSet) :
    ∑ v : Fin n, (M.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)))).card = 2 * M.card := by
  classical
  calc ∑ v : Fin n, (M.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)))).card
      = ∑ v : Fin n, ∑ e ∈ M, if v ∈ (e : Sym2 (Fin n)) then 1 else 0 := by
        apply Finset.sum_congr rfl; intro v _; rw [Finset.card_filter]
    _ = ∑ e ∈ M, ∑ v : Fin n, if v ∈ (e : Sym2 (Fin n)) then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ M, 2 := by
        apply Finset.sum_congr rfl; intro e _
        rw [← Finset.card_filter]; exact edge_card e
    _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem matching_le {n : ℕ} {G : SimpleGraph (Fin n)} (M : Finset G.edgeSet) (hM : IsMatching M)
    (v : Fin n) : (M.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)))).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  exact hM v a ha.1 b hb.1 ha.2 hb.2

theorem perfect_card {n : ℕ} {G : SimpleGraph (Fin n)} (M : Finset G.edgeSet)
    (hM : MulmuleyVV.Matching.IsPerfectMatchingEdges G M) (v : Fin n) :
    (M.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)))).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  obtain ⟨e, he, huniq⟩ := hM v
  refine ⟨e, ?_⟩
  ext f
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro hf; exact huniq f hf
  · rintro rfl; exact he

theorem perfect_isMatching {n : ℕ} {G : SimpleGraph (Fin n)} (M : Finset G.edgeSet)
    (hM : MulmuleyVV.Matching.IsPerfectMatchingEdges G M) : IsMatching M := by
  intro v e he f hf hve hvf
  obtain ⟨g, _, huniq⟩ := hM v
  rw [huniq e ⟨he, hve⟩, huniq f ⟨hf, hvf⟩]

theorem card_le_matchingNumber {n : ℕ} {G : SimpleGraph (Fin n)} (M : Finset G.edgeSet)
    (hM : IsMatching M) : M.card ≤ matchingNumber G := by
  classical
  unfold matchingNumber
  exact Finset.le_sup (f := Finset.card) (by simp [hM])

theorem max_is_perfect {n : ℕ} {G : SimpleGraph (Fin n)} (M0 M : Finset G.edgeSet)
    (h0 : MulmuleyVV.Matching.IsPerfectMatchingEdges G M0) (hM : IsMatching M)
    (hcard : M.card = matchingNumber G) : MulmuleyVV.Matching.IsPerfectMatchingEdges G M := by
  classical
  have hn : 2 * M0.card = n := by
    rw [← double_count M0]
    simp [perfect_card M0 h0]
  have h0le := card_le_matchingNumber M0 (perfect_isMatching M0 h0)
  have hsum := double_count M
  have hle := matching_le M hM
  have hall : ∀ v : Fin n, (M.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)))).card = 1 := by
    by_contra hne
    push_neg at hne
    obtain ⟨v0, hv0⟩ := hne
    have hv0' : (M.filter (fun e : G.edgeSet => v0 ∈ (e : Sym2 (Fin n)))).card = 0 := by
      have := hle v0; omega
    have hlt : ∑ v : Fin n, (M.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)))).card < ∑ _v : Fin n, 1 := by
      apply Finset.sum_lt_sum (fun v _ => hle v) ⟨v0, Finset.mem_univ _, by omega⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
    omega
  intro v
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp (hall v)
  have hem : e ∈ M.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n))) := by rw [he]; exact Finset.mem_singleton_self e
  refine ⟨e, (Finset.mem_filter.mp hem), ?_⟩
  intro f hf
  have : f ∈ M.filter (fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n))) := Finset.mem_filter.mpr hf
  rw [he] at this
  exact Finset.mem_singleton.mp this

end PMReductionAux

theorem solution : CatalyticMatching.General.InCLP CatalyticMatching.General.perfectGraphDomain
    CatalyticMatching.General.perfectMatchingRelation := by
  obtain ⟨Mach, C, k, p, hC, h⟩ := CatalyticMatching.General.maximum_matching_in_clp
  refine ⟨Mach, C, k, p, hC, ?_⟩
  rintro x ⟨n, G, hx, M0, hM0⟩ τ hτ
  obtain ⟨t, ht, c, hrun, hst, hcat, hR, hwb⟩ := h x ⟨n, G, hx⟩ τ hτ
  refine ⟨t, ht, c, hrun, hst, hcat, ?_, hwb⟩
  obtain ⟨m, G', M, hx', hy, hM, hcard⟩ := hR
  have hs := PMReductionAux.graphBits_inj G G' (hx.symm.trans hx')
  obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.mp hs
  cases hh
  exact ⟨n, G, M, hx, hy, PMReductionAux.max_is_perfect M0 M hM0 hM hcard⟩
