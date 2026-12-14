-- Prove2me | solution 2 for HallReps.CDR.theorem1_hall
-- status  : ACCEPTED   (prove)
-- author  : @Noah Amsel
-- created : 2026-12-14T03:39:40.643665+00:00
-- url     : https://prove2.me/submissions/90df6482-355e-4d9d-8109-680302c44b1d

import Mathlib
import Theorems.hex_d6.hex_91.Thm_MatousekLP_Integrality_konig
import Definitions.hex_af.hex_8d.Def_HallReps_CDR_System

/-!
# Bridge: König's theorem ⇒ Hall's theorem

Target: `HallReps.CDR.theorem1_hall` (a545816e). Source: `MatousekLP.Integrality.konig` (d6915922),
König's theorem for a bipartite graph with an arbitrary bipartition.

Reichmeider, *The Equivalence of Some Combinatorial Matching Theorems* (PhD thesis, Adelphi
University, 1978), Theorem 3-10 (p. 52) derives Hall from the König–Egerváry theorem; the cover
count in step 2 is the one in the proof of Theorem 3-8 (p. 50). Step 1 is the extension to finitely
many arbitrary sets, which p. 41 calls easy and leaves to the reader. The target allows infinite
sets `T i` over a finite index type, so the proof has two steps.

1. *Shrink.* With `n = |ι|`, keep each finite `T i` and replace each infinite one by a subset
   of `n` elements. Hall's condition survives. A finite `s` either contains an index whose set
   was cut to `n ≥ |s|` elements, or none of its sets changed.
2. *Finite case via König.* Let `U` be the union of the sets, and take the bipartite graph on
   `ι ⊕ U`, with classes `ι` and `U`, in which `i ~ x` iff `x ∈ T i`. Let `C` be any cover, and
   `S` the indices not in `C`. Then `C` contains all of `N(S)`, so
   `|C| ≥ (|ι| - |S|) + |N(S)| ≥ |ι|`. König gives a maximum matching and a minimum cover of the
   same size, so the matching has at least `|ι|` edges. Distinct edges have distinct ends in
   `ι`, so every index is matched, and the partners are distinct representatives.
-/

open Finset HallReps.CDR

namespace KonigToHall

/-! ### Step 1: shrink the sets -/

theorem exists_finite_subsystem {ι α : Type*} [Finite ι] [DecidableEq α] (T : ι → Set α)
    (h : HallCondition T) :
    ∃ T' : ι → Finset α, (∀ i, (T' i : Set α) ⊆ T i) ∧
      ∀ s : Finset ι, s.card ≤ (s.biUnion T').card := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ i, ∃ t : Finset α, (t : Set α) ⊆ T i ∧ ((T i).Finite → (t : Set α) = T i) ∧
      ((T i).Infinite → t.card = Fintype.card ι) := by
    intro i
    by_cases hfin : (T i).Finite
    · exact ⟨hfin.toFinset, by simp, fun _ => by simp, fun hinf => absurd hfin hinf⟩
    · obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hfin (Fintype.card ι)
      exact ⟨t, hts, fun hf => absurd hf hfin, fun _ => htc⟩
  choose T' hsub hfin hinf using key
  refine ⟨T', hsub, fun s => ?_⟩
  by_cases hs : ∃ i ∈ s, (T i).Infinite
  · obtain ⟨i, hi, hiinf⟩ := hs
    calc s.card ≤ Fintype.card ι := card_le_univ s
      _ = (T' i).card := (hinf i hiinf).symm
      _ ≤ (s.biUnion T').card := card_le_card (subset_biUnion_of_mem T' hi)
  · push Not at hs
    have heq : (⋃ i ∈ s, T i) = ↑(s.biUnion T') := by
      ext x
      simp only [Set.mem_iUnion, coe_biUnion, mem_coe, exists_prop]
      constructor <;> rintro ⟨i, hi, hx⟩ <;> refine ⟨i, hi, ?_⟩
      · rw [← mem_coe, hfin i (hs i hi)]; exact hx
      · rw [← hfin i (hs i hi)]; exact hx
    have := h s
    rw [heq, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this

/-! ### Step 2: the finite case, from König -/

section Finite

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] (T : ι → Finset α)

/-- The elements occurring in some set. -/
abbrev U := {x // x ∈ univ.biUnion T}

/-- The bipartite incidence graph on `ι ⊕ U`: `inl i ~ inr x` iff `x ∈ T i`. -/
def incGraph : SimpleGraph (ι ⊕ U T) where
  Adj p q := (∃ i u, p = Sum.inl i ∧ q = Sum.inr u ∧ u.1 ∈ T i) ∨
    (∃ i u, q = Sum.inl i ∧ p = Sum.inr u ∧ u.1 ∈ T i)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => by rcases h with ⟨i, u, rfl, h2, -⟩ | ⟨i, u, rfl, h2, -⟩ <;> simp at h2⟩

theorem incGraph_bipartite : MatousekLP.Integrality.IsBipartite (incGraph T) := by
  refine ⟨univ.filter fun p => p.isLeft, univ.filter fun p => p.isRight, ?_, ?_, ?_⟩
  · rw [disjoint_filter]; rintro (_ | _) <;> simp
  · ext (_ | _) <;> simp
  · rintro u v (⟨i, w, rfl, rfl, -⟩ | ⟨i, w, rfl, rfl, -⟩) <;> simp

omit [DecidableEq ι] in
theorem edge_form {e : Sym2 (ι ⊕ U T)} (he : e ∈ (incGraph T).edgeSet) :
    ∃ i u, u.1 ∈ T i ∧ e = s(Sum.inl i, Sum.inr u) := by
  induction e using Sym2.ind with | h p q => ?_
  rw [SimpleGraph.mem_edgeSet] at he
  rcases he with ⟨i, u, rfl, rfl, hu⟩ | ⟨i, u, rfl, rfl, hu⟩
  · exact ⟨i, u, hu, rfl⟩
  · exact ⟨i, u, hu, Sym2.eq_swap⟩

/-- Every cover has at least `|ι|` vertices, by Hall's condition. -/
theorem card_le_of_isVertexCover (h : ∀ s : Finset ι, s.card ≤ (s.biUnion T).card)
    {C : Finset (ι ⊕ U T)} (hC : (incGraph T).IsVertexCover (C : Set (ι ⊕ U T))) :
    Fintype.card ι ≤ C.card := by
  let S := univ.filter fun i => (Sum.inl i : ι ⊕ U T) ∉ C
  let g : ι ⊕ U T → ι ⊕ α := Sum.elim Sum.inl fun u => Sum.inr u.1
  have hsub : Sᶜ.disjSum (S.biUnion T) ⊆ C.image g := by
    rintro (i | x) hz
    · rw [inl_mem_disjSum] at hz
      simp only [S, mem_compl, mem_filter, mem_univ, true_and, not_not] at hz
      exact mem_image.2 ⟨_, hz, rfl⟩
    · rw [inr_mem_disjSum, mem_biUnion] at hz
      obtain ⟨i, hi, hx⟩ := hz
      simp only [S, mem_filter, mem_univ, true_and] at hi
      have hxU : x ∈ univ.biUnion T := mem_biUnion.2 ⟨i, mem_univ _, hx⟩
      rcases hC (Or.inl ⟨i, ⟨x, hxU⟩, rfl, rfl, hx⟩) with h' | h'
      · exact absurd h' hi
      · exact mem_image.2 ⟨_, h', rfl⟩
  have h1 := card_le_card hsub
  rw [card_disjSum, card_compl] at h1
  have h2 := h S
  have h3 := card_image_le (s := C) (f := g)
  have h4 : S.card ≤ Fintype.card ι := card_le_univ S
  omega

/-- A matching with at least `|ι|` edges matches every index; the partners are an SDR. -/
theorem exists_sdr_of_matching {M : Finset (Sym2 (ι ⊕ U T))}
    (hM : MatousekLP.Integrality.IsMatching (incGraph T) M) (hcard : Fintype.card ι ≤ M.card) :
    ∃ a : ι → α, Function.Injective a ∧ ∀ i, a i ∈ T i := by
  have hshare : ∀ e ∈ M, ∀ f ∈ M, ∀ x, x ∈ e → x ∈ f → e = f := fun e he f hf x hxe hxf =>
    card_le_one.1 (hM.2 x) e (mem_filter.2 ⟨he, hxe⟩) f (mem_filter.2 ⟨hf, hxf⟩)
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨isEmptyElim, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  -- the index end of each matching edge; distinct edges have distinct index ends
  have hL : ∀ e ∈ M, ∃ i, (Sum.inl i : ι ⊕ U T) ∈ e := by
    intro e he
    obtain ⟨i, u, -, rfl⟩ := edge_form T (hM.1 e he)
    exact ⟨i, Sym2.mem_mk_left _ _⟩
  choose! li hli using hL
  have himg : M.image li = univ := by
    refine eq_univ_of_card _ (le_antisymm (card_le_univ _) ?_)
    rw [card_image_of_injOn fun e he f hf hef =>
      hshare e he f hf _ (hli e he) (by rw [show li e = li f from hef]; exact hli f hf)]
    exact hcard
  have key : ∀ i, ∃ u : U T, u.1 ∈ T i ∧ s(Sum.inl i, Sum.inr u) ∈ M := by
    intro i
    obtain ⟨e, he, rfl⟩ := mem_image.1 (himg ▸ mem_univ i)
    obtain ⟨j, u, hu, rfl⟩ := edge_form T (hM.1 e he)
    rcases Sym2.mem_iff.1 (hli _ he) with h' | h'
    · rw [Sum.inl.inj h']; exact ⟨u, hu, he⟩
    · simp at h'
  choose a' ha'T ha'M using key
  refine ⟨fun i => (a' i).1, fun i j hij => ?_, ha'T⟩
  have hu : a' i = a' j := Subtype.ext hij
  have := hshare _ (ha'M i) _ (ha'M j) (Sum.inr (a' i)) (Sym2.mem_mk_right _ _)
    (by rw [hu]; exact Sym2.mem_mk_right _ _)
  rcases Sym2.eq_iff.1 this with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Sum.inl.inj h1
  · simp at h1

theorem finite_hall (h : ∀ s : Finset ι, s.card ≤ (s.biUnion T).card) :
    ∃ a : ι → α, Function.Injective a ∧ ∀ i, a i ∈ T i := by
  obtain ⟨M, hM, -, C, hC, -, hMC⟩ := MatousekLP.Integrality.konig _ (incGraph_bipartite T)
  exact exists_sdr_of_matching T hM (hMC ▸ card_le_of_isVertexCover T h hC)

end Finite

end KonigToHall

open KonigToHall in
theorem solution {ι α : Type*} [Finite ι] (T : ι → Set α) (h : HallCondition T) :
    ∃ a : ι → α, IsCDR T a := by
  classical
  obtain ⟨T', hsub, hT'⟩ := exists_finite_subsystem T h
  have := Fintype.ofFinite ι
  obtain ⟨a, ha, hmem⟩ := finite_hall T' hT'
  exact ⟨a, ha, fun i => hsub i (hmem i)⟩
