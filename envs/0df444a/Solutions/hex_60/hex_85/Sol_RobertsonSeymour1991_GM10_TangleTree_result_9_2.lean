-- Prove2me | solution 1 for RobertsonSeymour1991.GM10.TangleTree.result_9_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:33:12.321185+00:00
-- url     : https://prove2.me/submissions/e7f77a16-5488-4656-aba8-bce4be1658f0

import Mathlib
import Definitions.hex_ed.hex_f7.Def_RobertsonSeymour1991_GM10_TangleTree_Hypergraph
import Definitions.hex_ac.hex_78.Def_RobertsonSeymour1991_GM10_TangleTree_TieBreaker

set_option autoImplicit false

namespace RobertsonSeymour1991.GM10.TangleTree

open RobertsonSeymour1991.GM10.TangleTree.Hypergraph

variable {V E : Type}

lemma sub_eq_iff {G : Hypergraph V E} (A B : G.Sub) :
    A = B ↔ A.verts = B.verts ∧ A.edges = B.edges := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; exact Sub.ext h1 h2

lemma sep_swap {G : Hypergraph V E} {A B : G.Sub} (h : IsSeparation A B) : IsSeparation B A := by
  obtain ⟨hu, hi⟩ := h
  rw [sub_eq_iff] at hu
  refine ⟨?_, ?_⟩
  · rw [sub_eq_iff]
    exact ⟨by rw [← hu.1]; exact Set.union_comm _ _, by rw [← hu.2]; exact Set.union_comm _ _⟩
  · rw [Set.inter_comm]; exact hi

lemma sep_union_inter {G : Hypergraph V E} {A B C D : G.Sub} (hAB : IsSeparation A B)
    (hCD : IsSeparation C D) : IsSeparation (A.union C) (B.inter D) := by
  obtain ⟨hu, hi⟩ := hAB
  obtain ⟨hu', hi'⟩ := hCD
  rw [sub_eq_iff] at hu hu'
  change A.verts ∪ B.verts = Set.univ ∧ A.edges ∪ B.edges = Set.univ at hu
  change C.verts ∪ D.verts = Set.univ ∧ C.edges ∪ D.edges = Set.univ at hu'
  change A.edges ∩ B.edges = ∅ at hi
  change C.edges ∩ D.edges = ∅ at hi'
  refine ⟨?_, ?_⟩
  · rw [sub_eq_iff]
    constructor
    · show (A.verts ∪ C.verts) ∪ (B.verts ∩ D.verts) = Set.univ
      rw [Set.eq_univ_iff_forall]; intro x
      have h1 : x ∈ A.verts ∪ B.verts := by rw [hu.1]; trivial
      have h2 : x ∈ C.verts ∪ D.verts := by rw [hu'.1]; trivial
      simp only [Set.mem_union, Set.mem_inter_iff] at h1 h2 ⊢; tauto
    · show (A.edges ∪ C.edges) ∪ (B.edges ∩ D.edges) = Set.univ
      rw [Set.eq_univ_iff_forall]; intro x
      have h1 : x ∈ A.edges ∪ B.edges := by rw [hu.2]; trivial
      have h2 : x ∈ C.edges ∪ D.edges := by rw [hu'.2]; trivial
      simp only [Set.mem_union, Set.mem_inter_iff] at h1 h2 ⊢; tauto
  · show (A.edges ∪ C.edges) ∩ (B.edges ∩ D.edges) = ∅
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨h1 | h1, h2, h3⟩
    · have : x ∈ A.edges ∩ B.edges := ⟨h1, h2⟩; rw [hi] at this; exact this
    · have : x ∈ C.edges ∩ D.edges := ⟨h1, h3⟩; rw [hi'] at this; exact this

lemma top_of_sep {G : Hypergraph V E} {A B : G.Sub} (h : IsSeparation A B) :
    A.verts ∪ B.verts = Set.univ ∧ A.edges ∪ B.edges = Set.univ := by
  have := h.1; rw [sub_eq_iff] at this; exact this

section Tie
variable [Fintype V] [Fintype E] {G : Hypergraph V E}

open Classical in
/-- The elements (vertices and edges) of a subhypergraph, as a finset of `V ⊕ E`. -/
noncomputable def PU (A : G.Sub) : Finset (V ⊕ E) :=
  Finset.univ.filter (fun u => Sum.elim (· ∈ A.verts) (· ∈ A.edges) u)

lemma mem_PU (A : G.Sub) (u : V ⊕ E) :
    u ∈ PU A ↔ Sum.elim (· ∈ A.verts) (· ∈ A.edges) u := by
  simp [PU]

open Classical in
lemma PU_union (A C : G.Sub) : PU (A.union C) = PU A ∪ PU C := by
  ext u; rw [Finset.mem_union, mem_PU, mem_PU, mem_PU]
  cases u <;> rfl

open Classical in
lemma PU_inter (A C : G.Sub) : PU (A.inter C) = PU A ∩ PU C := by
  ext u; rw [Finset.mem_inter, mem_PU, mem_PU, mem_PU]
  cases u <;> rfl

lemma le_of_PU {A C : G.Sub} (h : PU A ⊆ PU C) : A.le C := by
  constructor
  · intro v hv
    have := h ((mem_PU A (Sum.inl v)).2 hv)
    exact (mem_PU C (Sum.inl v)).1 this
  · intro e he
    have := h ((mem_PU A (Sum.inr e)).2 he)
    exact (mem_PU C (Sum.inr e)).1 this

lemma eq_of_PU {A C : G.Sub} (h : PU A = PU C) : A = C := by
  have h1 := le_of_PU (le_of_eq h)
  have h2 := le_of_PU (le_of_eq h.symm)
  exact Sub.ext (Set.Subset.antisymm h1.1 h2.1) (Set.Subset.antisymm h1.2 h2.2)

lemma union_of_le {A C : G.Sub} (h : A.le C) : A.union C = C := by
  rw [sub_eq_iff]
  exact ⟨Set.union_eq_self_of_subset_left h.1, Set.union_eq_self_of_subset_left h.2⟩

lemma union_of_le' {A C : G.Sub} (h : C.le A) : A.union C = A := by
  rw [sub_eq_iff]
  exact ⟨Set.union_eq_self_of_subset_right h.1, Set.union_eq_self_of_subset_right h.2⟩

lemma inter_of_le {A C : G.Sub} (h : A.le C) : A.inter C = A := by
  rw [sub_eq_iff]
  exact ⟨Set.inter_eq_self_of_subset_left h.1, Set.inter_eq_self_of_subset_left h.2⟩

lemma inter_of_le' {A C : G.Sub} (h : C.le A) : A.inter C = C := by
  rw [sub_eq_iff]
  exact ⟨Set.inter_eq_self_of_subset_right h.1, Set.inter_eq_self_of_subset_right h.2⟩

open Classical in
lemma ncard_fin {α : Type*} [Fintype α] (S : Set α) :
    S.ncard = (Finset.univ.filter (· ∈ S)).card := by
  rw [Set.ncard_eq_toFinset_card']; congr 1; ext; simp

open Classical in
lemma ord_mod {A B C D : G.Sub} (hAB : IsSeparation A B) (hCD : IsSeparation C D) :
    order (A.union C) (B.inter D) + order (A.inter C) (B.union D) = order A B + order C D := by
  have t1 := (top_of_sep hAB).1
  have t2 := (top_of_sep hCD).1
  show ((A.verts ∪ C.verts) ∩ (B.verts ∩ D.verts)).ncard +
      ((A.verts ∩ C.verts) ∩ (B.verts ∪ D.verts)).ncard =
      (A.verts ∩ B.verts).ncard + (C.verts ∩ D.verts).ncard
  simp only [ncard_fin, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have h1 : v ∈ A.verts ∪ B.verts := by rw [t1]; trivial
  have h2 : v ∈ C.verts ∪ D.verts := by rw [t2]; trivial
  rw [Set.mem_union] at h1 h2
  by_cases ha : v ∈ A.verts <;> by_cases hb : v ∈ B.verts <;> by_cases hc : v ∈ C.verts <;>
    by_cases hd : v ∈ D.verts <;> simp [ha, hb, hc, hd] at h1 h2 ⊢

/-- The strictly submodular part. -/
def fz (N z : ℕ) : ℤ := (z : ℤ) * (2 * N + 1 - z)

lemma fz_defect {α : Type*} [DecidableEq α] (N : ℕ) (X Y : Finset α) :
    fz N (X ∪ Y).card + fz N (X ∩ Y).card + 2 * ((X \ Y).card * (Y \ X).card : ℕ) =
      fz N X.card + fz N Y.card := by
  have h1 := Finset.card_union_add_card_inter X Y
  have h2 := Finset.card_sdiff_add_card_inter X Y
  have h3 := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm] at h3
  simp only [fz]
  push_cast
  have e1 : ((X ∪ Y).card : ℤ) = (X \ Y).card + (Y \ X).card + (X ∩ Y).card := by
    have : ((X ∪ Y).card : ℤ) + (X ∩ Y).card = X.card + Y.card := by exact_mod_cast h1
    have h2' : ((X \ Y).card : ℤ) + (X ∩ Y).card = X.card := by exact_mod_cast h2
    have h3' : ((Y \ X).card : ℤ) + (X ∩ Y).card = Y.card := by exact_mod_cast h3
    linarith
  have h2' : ((X \ Y).card : ℤ) + (X ∩ Y).card = X.card := by exact_mod_cast h2
  have h3' : ((Y \ X).card : ℤ) + (X ∩ Y).card = Y.card := by exact_mod_cast h3
  rw [e1, ← h2', ← h3']
  ring

lemma fz_inj {N x y : ℕ} (hx : x ≤ N) (hy : y ≤ N) (h : fz N x = fz N y) : x = y := by
  simp only [fz] at h
  have : ((x : ℤ) - y) * (2 * N + 1 - x - y) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h' | h'
  · omega
  · exfalso; have : (x : ℤ) + y ≤ 2 * N := by exact_mod_cast (by omega : x + y ≤ 2 * N)
    linarith

lemma fz_bounds {N z : ℕ} (hz : z ≤ N) : 0 ≤ fz N z ∧ fz N z ≤ (2 * N + 1) ^ 2 := by
  simp only [fz]
  have : (z : ℤ) ≤ N := by exact_mod_cast hz
  have h0 : (0 : ℤ) ≤ z := by positivity
  constructor <;> nlinarith

lemma divmod_eq {K o1 o2 s1 s2 : ℤ} (h1 : 0 ≤ s1) (h1' : s1 < K) (h2 : 0 ≤ s2) (h2' : s2 < K)
    (h : K * o1 + s1 = K * o2 + s2) : o1 = o2 ∧ s1 = s2 := by
  have ho : o1 = o2 := by
    rcases lt_trichotomy o1 o2 with h3 | h3 | h3
    · exfalso
      have : K * o1 + K ≤ K * o2 := by nlinarith
      linarith
    · exact h3
    · exfalso
      have : K * o2 + K ≤ K * o1 := by nlinarith
      linarith
  subst ho
  exact ⟨rfl, by linarith⟩

end Tie

open Classical in
lemma main92 [Finite V] [Finite E] (G : Hypergraph V E) :
    ∃ (Λ : Type) (_ : LinearOrder Λ) (lam : G.Sub × G.Sub → Λ), G.IsTieBreaker lam := by
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite E
  have : Finite G.Sub := Finite.of_injective (fun A : G.Sub => (A.verts, A.edges))
    (by intro A B h; simp only [Prod.mk.injEq] at h; exact Sub.ext h.1 h.2)
  let ι : G.Sub → ℕ := fun A => (Finite.equivFin G.Sub A : ℕ)
  have hι : Function.Injective ι := by
    intro A B h; exact (Finite.equivFin G.Sub).injective (Fin.ext h)
  let N := Fintype.card (V ⊕ E)
  let s : G.Sub × G.Sub → ℤ := fun p => fz N (PU p.1).card + fz N (PU p.2).card
  let K : ℤ := 2 * (2 * N + 1) ^ 2 + 1
  let S : G.Sub × G.Sub → ℤ := fun p => K * (order p.1 p.2 : ℤ) + s p
  let k2 : G.Sub × G.Sub → ℕ ×ₗ ℕ := fun p => toLex (min (ι p.1) (ι p.2), max (ι p.1) (ι p.2))
  let lam : G.Sub × G.Sub → ℤ ×ₗ (ℕ ×ₗ ℕ) := fun p => toLex (S p, k2 p)
  have hs : ∀ p, 0 ≤ s p ∧ s p < K := by
    intro p
    have a1 := fz_bounds (N := N) (Finset.card_le_univ (PU p.1))
    have a2 := fz_bounds (N := N) (Finset.card_le_univ (PU p.2))
    simp only [s, K]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hsymm : ∀ A B : G.Sub, lam (A, B) = lam (B, A) := by
    intro A B
    simp only [lam, S, s, k2]
    rw [show order A B = order B A by
      show (A.verts ∩ B.verts).ncard = (B.verts ∩ A.verts).ncard; rw [Set.inter_comm],
      min_comm, max_comm, add_comm (fz N (PU A).card)]
  refine ⟨ℤ ×ₗ (ℕ ×ₗ ℕ), inferInstance, lam, ?_, ?_, ?_⟩
  · -- axiom (i)
    intro A B C D _ _
    constructor
    · intro h
      have h' := congrArg (fun x => (ofLex x).2) h
      simp only [lam, k2, ofLex_toLex] at h'
      have h'' := congrArg ofLex h'
      simp only [ofLex_toLex, Prod.mk.injEq] at h''
      obtain ⟨hmin, hmax⟩ := h''
      have : (ι A = ι C ∧ ι B = ι D) ∨ (ι A = ι D ∧ ι B = ι C) := by omega
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [hι h1, hι h2]
      · right; rw [hι h1, hι h2]
    · rintro (h | h)
      · rw [h]
      · rw [h]; exact (hsymm D C).symm ▸ rfl
  · -- axiom (ii)
    intro A B C D hAB hCD
    have hom := ord_mod hAB hCD
    have dP := fz_defect N (PU A) (PU C)
    have dQ := fz_defect N (PU B) (PU D)
    rw [← PU_union, ← PU_inter] at dP
    rw [← PU_union, ← PU_inter] at dQ
    have hsum : S (A.union C, B.inter D) + S (A.inter C, B.union D) +
        2 * (((PU A \ PU C).card * (PU C \ PU A).card : ℕ) : ℤ) +
        2 * (((PU B \ PU D).card * (PU D \ PU B).card : ℕ) : ℤ) = S (A, B) + S (C, D) := by
      simp only [S, s]
      have hom' : (order (A.union C) (B.inter D) : ℤ) + order (A.inter C) (B.union D) =
          order A B + order C D := by exact_mod_cast hom
      linear_combination dP + dQ + K * hom'
    have hsA := hs (A, B)
    have hsC := hs (C, D)
    have hs1 := hs (A.union C, B.inter D)
    have hs2 := hs (A.inter C, B.union D)
    by_cases h1 : S (A.union C, B.inter D) < S (A, B)
    · left; simp only [lam]; rw [Prod.Lex.toLex_le_toLex]; exact Or.inl h1
    by_cases h2 : S (A.inter C, B.union D) < S (C, D)
    · right; simp only [lam]; rw [Prod.Lex.toLex_lt_toLex]; exact Or.inl h2
    push Not at h1 h2
    have p1 : (0 : ℤ) ≤ (((PU A \ PU C).card * (PU C \ PU A).card : ℕ) : ℤ) := by positivity
    have p2 : (0 : ℤ) ≤ (((PU B \ PU D).card * (PU D \ PU B).card : ℕ) : ℤ) := by positivity
    have e1 : S (A.union C, B.inter D) = S (A, B) := by linarith
    have z1 : (((PU A \ PU C).card * (PU C \ PU A).card : ℕ) : ℤ) = 0 := by linarith
    have z2 : (((PU B \ PU D).card * (PU D \ PU B).card : ℕ) : ℤ) = 0 := by linarith
    have z1' : (PU A \ PU C).card * (PU C \ PU A).card = 0 := by exact_mod_cast z1
    have z2' : (PU B \ PU D).card * (PU D \ PU B).card = 0 := by exact_mod_cast z2
    -- s-values agree
    have es : s (A.union C, B.inter D) = s (A, B) :=
      (divmod_eq hs1.1 hs1.2 hsA.1 hsA.2 e1).2
    simp only [s, PU_union, PU_inter] at es
    have cardle : ∀ X : Finset (V ⊕ E), X.card ≤ N := fun X => Finset.card_le_univ X
    rcases Nat.mul_eq_zero.1 z1' with hP | hP <;> rcases Nat.mul_eq_zero.1 z2' with hQ | hQ
    · -- A ≤ C, B ≤ D
      have hAC : PU A ⊆ PU C := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hP)
      have hBD : PU B ⊆ PU D := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hQ)
      rw [Finset.union_eq_right.2 hAC, Finset.inter_eq_left.2 hBD] at es
      have hc : (PU C).card = (PU A).card := fz_inj (cardle _) (cardle _) (by linarith)
      have hCA : PU C = PU A := (Finset.eq_of_subset_of_card_le hAC (by omega)).symm
      have := eq_of_PU hCA
      subst this
      left
      rw [union_of_le (le_of_PU subset_rfl), inter_of_le (le_of_PU hBD)]
    · -- A ≤ C, D ≤ B
      have hAC : PU A ⊆ PU C := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hP)
      have hDB : PU D ⊆ PU B := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hQ)
      rw [union_of_le (le_of_PU hAC), inter_of_le' (le_of_PU hDB),
        inter_of_le (le_of_PU hAC), union_of_le' (le_of_PU hDB)]
      exact le_or_gt _ _
    · -- C ≤ A, B ≤ D
      have hCA : PU C ⊆ PU A := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hP)
      have hBD : PU B ⊆ PU D := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hQ)
      left
      rw [union_of_le' (le_of_PU hCA), inter_of_le (le_of_PU hBD)]
    · -- C ≤ A, D ≤ B
      have hCA : PU C ⊆ PU A := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hP)
      have hDB : PU D ⊆ PU B := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hQ)
      rw [Finset.union_eq_left.2 hCA, Finset.inter_eq_right.2 hDB] at es
      have hc : (PU D).card = (PU B).card := fz_inj (cardle _) (cardle _) (by linarith)
      have hDB' : PU D = PU B := Finset.eq_of_subset_of_card_le hDB (by omega)
      have := eq_of_PU hDB'
      subst this
      left
      rw [union_of_le' (le_of_PU hCA), inter_of_le (le_of_PU subset_rfl)]
  · -- axiom (iii)
    intro A B C D _ _ h
    simp only [lam]
    rw [Prod.Lex.toLex_lt_toLex]
    left
    simp only [S]
    have h1 := hs (A, B)
    have h2 := hs (C, D)
    have : (order A B : ℤ) + 1 ≤ order C D := by exact_mod_cast h
    nlinarith

end RobertsonSeymour1991.GM10.TangleTree

open RobertsonSeymour1991.GM10.TangleTree in
theorem solution {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E) :
    ∃ (Λ : Type) (_ : LinearOrder Λ) (lam : G.Sub × G.Sub → Λ), G.IsTieBreaker lam :=
  main92 G

#print axioms solution
