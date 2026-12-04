-- Prove2me | solution 1 for LooseHamHitting.Main.fact_3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:38:34.021907+00:00
-- url     : https://prove2.me/submissions/04cbba19-8409-4dc3-86a4-305240f47e07

import Mathlib
import Definitions.hex_61.hex_2d.Def_LooseHamHitting_Main_Hypergraph

open Classical LooseHamHitting.Main

namespace LHHF32

variable {β : Type*} {L : ℕ} {e : Fin L → Finset β}

lemma two_edges
    (hdisj : ∀ i j, i ≠ j → j ≠ finRotate L i → i ≠ finRotate L j → Disjoint (e i) (e j))
    {v : β} {i j : Fin L} (hij : i ≠ j) (hi : v ∈ e i) (hj : v ∈ e j) :
    v ∈ e i ∩ e (finRotate L i) ∨ v ∈ e j ∩ e (finRotate L j) := by
  by_cases h1 : j = finRotate L i
  · left; subst h1; exact Finset.mem_inter.2 ⟨hi, hj⟩
  by_cases h2 : i = finRotate L j
  · right; subst h2; exact Finset.mem_inter.2 ⟨hj, hi⟩
  exact (Finset.disjoint_left.1 (hdisj i j hij h1 h2) hi hj).elim

lemma pos_unique
    (hIdisj : ∀ i j, i ≠ j → Disjoint (e i ∩ e (finRotate L i)) (e j ∩ e (finRotate L j)))
    {v : β} {a b : Fin L} (ha : v ∈ e a ∩ e (finRotate L a))
    (hb : v ∈ e b ∩ e (finRotate L b)) : a = b := by
  by_contra h
  exact Finset.disjoint_left.1 (hIdisj a b h) ha hb

lemma deg_le_two
    (hdisj : ∀ i j, i ≠ j → j ≠ finRotate L i → i ≠ finRotate L j → Disjoint (e i) (e j))
    (hIdisj : ∀ i j, i ≠ j → Disjoint (e i ∩ e (finRotate L i)) (e j ∩ e (finRotate L j)))
    (v : β) : (Finset.univ.filter (fun i : Fin L => v ∈ e i)).card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.1 h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
  rcases two_edges hdisj hij hi hj with a1 | a1 <;>
  rcases two_edges hdisj hjk hj hk with a2 | a2 <;>
  rcases two_edges hdisj hik hi hk with a3 | a3 <;>
  · have := pos_unique hIdisj a1 a2
    have := pos_unique hIdisj a1 a3
    have := pos_unique hIdisj a2 a3
    subst_vars
    contradiction

end LHHF32

open LHHF32 in
theorem solution {β : Type*} (V : Finset β) (G M C : Finset (Finset β)) (n s k : ℕ)
    (hG : IsThreeGraph V G) (hM : IsMatching V M) (hC : IsMixedHamCycle V G M C)
    (hn : V.card = n) (hs : M.card = s) (hk : (C.filter (fun f => f.card = 3)).card = k) :
    (∀ v ∈ matchedVerts M, (C.filter (fun f => f.card = 3 ∧ v ∈ f)).card = 1 ∧
        (M.filter (fun p => v ∈ p)).card = 1) ∧
      ((privateVerts V C).card = k ∧ (intersectionVerts V C).card = k + s ∧
        (intersectionVerts V C ∩ matchedVerts M).card = 2 * s ∧
        ((intersectionVerts V C \ matchedVerts M).card : ℤ) = (k : ℤ) - s) ∧
      (n = 2 * k + s ∧ k = (n - s) / 2 ∧ Even (n + s)) := by
  obtain ⟨hMC, hCf, hcov, L, e, hL3, hinj, himg, hI1, hIdisj, hdisj⟩ := hC
  set σ := finRotate L with hσ
  -- every edge has at least two vertices
  have hcard2 : ∀ f ∈ C, 2 ≤ f.card := by
    intro f hf
    rcases hCf f hf with h | ⟨-, h⟩
    · rw [(hM.1 f h).2]
    · omega
  have heC : ∀ i, e i ∈ C := fun i => himg ▸ Finset.mem_image_of_mem e (Finset.mem_univ i)
  have hσne : ∀ i, σ i ≠ i := by
    intro i h
    have := hI1 i
    rw [h, Finset.inter_self] at this
    have := hcard2 _ (heC i)
    omega
  have hVsub : ∀ f ∈ C, f ⊆ V := by
    intro f hf x hx
    rw [← hcov]
    exact Finset.mem_biUnion.2 ⟨f, hf, hx⟩
  -- degree in terms of indices
  have hdegidx : ∀ v, cycleDegree C v = (Finset.univ.filter (fun i : Fin L => v ∈ e i)).card := by
    intro v
    unfold cycleDegree
    rw [← himg, Finset.filter_image, Finset.card_image_of_injective _ hinj]
  have D1 : ∀ v, cycleDegree C v ≤ 2 := fun v => (hdegidx v).symm ▸ deg_le_two hdisj hIdisj v
  have D2 : ∀ v ∈ V, 1 ≤ cycleDegree C v := by
    intro v hv
    rw [← hcov] at hv
    obtain ⟨f, hf, hvf⟩ := Finset.mem_biUnion.1 hv
    exact Finset.card_pos.2 ⟨f, Finset.mem_filter.2 ⟨hf, hvf⟩⟩
  have D3 : ∀ v i, v ∈ e i ∩ e (σ i) → cycleDegree C v = 2 := by
    intro v i hv
    rw [Finset.mem_inter] at hv
    refine le_antisymm (D1 v) ?_
    rw [hdegidx]
    exact Finset.one_lt_card.2 ⟨i, by simp [hv.1], σ i, by simp [hv.2], (hσne i).symm⟩
  have D4 : ∀ v, cycleDegree C v = 2 → ∃ i, v ∈ e i ∩ e (σ i) := by
    intro v hv
    rw [hdegidx] at hv
    obtain ⟨i, j, hij, hfil⟩ := Finset.card_eq_two.1 hv
    have hi : v ∈ e i := by
      have : i ∈ Finset.univ.filter (fun i : Fin L => v ∈ e i) := by rw [hfil]; simp
      simpa using this
    have hj : v ∈ e j := by
      have : j ∈ Finset.univ.filter (fun i : Fin L => v ∈ e i) := by rw [hfil]; simp
      simpa using this
    rcases two_edges hdisj hij hi hj with h | h
    · exact ⟨i, h⟩
    · exact ⟨j, h⟩
  -- intersection vertices are the consecutive meets
  have hinter : intersectionVerts V C = Finset.univ.biUnion (fun i => e i ∩ e (σ i)) := by
    ext v
    simp only [intersectionVerts, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨-, h⟩
      exact D4 v h
    · rintro ⟨i, hi⟩
      exact ⟨hVsub _ (heC i) (Finset.mem_inter.1 hi).1, D3 v i hi⟩
  have hCcard : C.card = L := by
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hCM : C.filter (fun f => ¬ f.card = 3) = M := by
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hf, h3⟩
      rcases hCf f hf with h | ⟨-, h⟩
      · exact h
      · exact (h3 h).elim
    · intro hf
      exact ⟨hMC hf, by rw [(hM.1 f hf).2]; omega⟩
  have hLks : L = k + s := by
    rw [← hCcard, ← Finset.card_filter_add_card_filter_not (fun f : Finset β => f.card = 3),
      hk, hCM, hs]
  have hintercard : (intersectionVerts V C).card = k + s := by
    rw [hinter, Finset.card_biUnion]
    · simp [hI1, hLks]
    · intro i _ j _ hij
      exact hIdisj i j hij
  -- double counting
  have hsumC : ∑ f ∈ C, f.card = 2 * s + 3 * k := by
    rw [← Finset.sum_filter_add_sum_filter_not C (fun f : Finset β => f.card = 3), hCM]
    rw [Finset.sum_congr rfl (fun f hf => (Finset.mem_filter.1 hf).2),
      Finset.sum_congr rfl (fun f hf => (hM.1 f hf).2)]
    simp [hk, hs]
    ring
  have hdc : ∑ v ∈ V, cycleDegree C v = ∑ f ∈ C, f.card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := V) (t := C) (r := fun v f => v ∈ f)
    unfold cycleDegree
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
    rw [this]
    refine Finset.sum_congr rfl (fun f hf => ?_)
    congr 1
    ext x
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx => hVsub f hf hx
  have hsumV : ∑ v ∈ V, cycleDegree C v = n + (intersectionVerts V C).card := by
    rw [Finset.sum_congr rfl (g := fun v => 1 + if cycleDegree C v = 2 then 1 else 0)]
    · rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hn,
        ← Finset.card_filter]
      rfl
    · intro v hv
      have := D1 v
      have := D2 v hv
      split_ifs with h <;> omega
  have hpriv : (privateVerts V C).card + (intersectionVerts V C).card = n := by
    rw [← hn, ← Finset.card_filter_add_card_filter_not
      (fun v => cycleDegree C v = 1) (s := V)]
    congr 1
    unfold intersectionVerts
    congr 1
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hv, h⟩
      exact ⟨hv, by omega⟩
    · rintro ⟨hv, h⟩
      exact ⟨hv, by have := D1 v; have := D2 v hv; omega⟩
  have hn2 : n = 2 * k + s := by
    have := hsumV.symm.trans (hdc.trans hsumC)
    omega
  -- matched vertices
  have hmatchedcard : (matchedVerts M).card = 2 * s := by
    unfold matchedVerts
    rw [Finset.card_biUnion]
    · simp only [id]
      rw [Finset.sum_congr rfl (g := fun _ => 2) (fun p hp => (hM.1 p hp).2)]
      simp [hs, mul_comm]
    · intro x hx y hy hxy
      exact hM.2 hx hy hxy
  have hmatched_inter : ∀ v ∈ matchedVerts M, v ∈ intersectionVerts V C := by
    intro v hv
    obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.1 hv
    have hpC := hMC hp
    rw [← himg] at hpC
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hpC
    have hpcard := (hM.1 (e i) hp).2
    have hai : σ (σ.symm i) = i := σ.apply_symm_apply i
    have hane : σ.symm i ≠ i := fun h => hσne i (by have := hai; rw [h] at this; exact this)
    have hsub : (e (σ.symm i) ∩ e (σ (σ.symm i))) ∪ (e i ∩ e (σ i)) ⊆ e i := by
      rw [hai]
      exact Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left
    have hcu : ((e (σ.symm i) ∩ e (σ (σ.symm i))) ∪ (e i ∩ e (σ i))).card = 2 := by
      rw [Finset.card_union_of_disjoint (hIdisj _ i hane), hI1, hI1]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← heq] at hvp
    rw [hinter, Finset.mem_biUnion]
    rcases Finset.mem_union.1 hvp with h | h
    · exact ⟨_, Finset.mem_univ _, h⟩
    · exact ⟨_, Finset.mem_univ _, h⟩
  have hIM : intersectionVerts V C ∩ matchedVerts M = matchedVerts M :=
    Finset.inter_eq_right.2 hmatched_inter
  refine ⟨?_, ⟨by omega, hintercard, by rw [hIM, hmatchedcard], ?_⟩, hn2, by omega, ⟨k + s, by omega⟩⟩
  · intro v hv
    obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.1 hv
    have hpair : M.filter (fun q => v ∈ q) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hvq⟩
        by_contra hqp
        exact Finset.disjoint_left.1 (hM.2 hq hp hqp) hvq hvp
      · rintro rfl
        exact ⟨hp, hvp⟩
    have hpaircard : (M.filter (fun q => v ∈ q)).card = 1 := by rw [hpair]; rfl
    refine ⟨?_, hpaircard⟩
    have hdeg : cycleDegree C v = 2 := by
      have := hmatched_inter v hv
      simp only [intersectionVerts, Finset.mem_filter] at this
      exact this.2
    have hsplit := Finset.card_filter_add_card_filter_not (s := C.filter (fun f => v ∈ f))
      (fun f : Finset β => f.card = 3)
    have h1 : (C.filter (fun f => v ∈ f)).filter (fun f => f.card = 3) =
        C.filter (fun f => f.card = 3 ∧ v ∈ f) := by
      ext f; simp only [Finset.mem_filter]; tauto
    have h2 : (C.filter (fun f => v ∈ f)).filter (fun f => ¬ f.card = 3) =
        M.filter (fun q => v ∈ q) := by
      rw [← hCM]
      ext f; simp only [Finset.mem_filter]; tauto
    unfold cycleDegree at hdeg
    rw [h1, h2, hpaircard, hdeg] at hsplit
    omega
  · have := Finset.card_sdiff_add_card_eq_card hmatched_inter
    rw [hintercard, hmatchedcard] at this
    omega
