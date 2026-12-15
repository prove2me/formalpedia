-- Prove2me | solution 1 for BeyondGomoryHu.Units.observation_3_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:42:57.626061+00:00
-- url     : https://prove2.me/submissions/3aff7432-8800-437a-8049-1e8d3ac6a651

import Mathlib
import Definitions.hex_f3.hex_f3.Def_BeyondGomoryHu_Units_Hierarchy

set_option autoImplicit false

open BeyondGomoryHu.Units

section CutBasics
variable {V : Type} [Fintype V] [DecidableEq V]

theorem bgh_cap_eq_sum (G : WGraph V) (A : Finset V) :
    cap G A = ∑ a, ∑ b, if a ∈ A ∧ b ∉ A then G.w a b else 0 := by
  unfold cap
  have h1 : ∀ a ∈ A, ∑ b ∈ Aᶜ, G.w a b = ∑ b, if a ∈ A ∧ b ∉ A then G.w a b else 0 := by
    intro a ha
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
    · intro b hb
      simp at hb
      simp [hb]
    · intro b hb
      simp [ha, Finset.mem_compl.mp hb]
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro a _ ha
  simp [ha]

theorem bgh_cap_submod (G : WGraph V) (A B : Finset V) :
    cap G (A ∩ B) + cap G (A ∪ B) ≤ cap G A + cap G B := by
  simp only [bgh_cap_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro a _
  apply Finset.sum_le_sum; intro b _
  simp only [Finset.mem_inter, Finset.mem_union]
  by_cases h1 : a ∈ A <;> by_cases h2 : a ∈ B <;> by_cases h3 : b ∈ A <;>
    by_cases h4 : b ∈ B <;> simp [h1, h2, h3, h4]

theorem bgh_cap_compl (G : WGraph V) (A : Finset V) : cap G Aᶜ = cap G A := by
  simp only [bgh_cap_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [G.symm b a]
  simp only [Finset.mem_compl, not_not]
  by_cases h1 : a ∈ A <;> by_cases h2 : b ∈ A <;> simp [h1, h2]

theorem bgh_isCut_of {S A : Finset V} {p q : V} (hp : p ∈ S) (hpA : p ∈ A) (hq : q ∈ S)
    (hqA : q ∉ A) : IsCut S A :=
  ⟨⟨p, by simp [hp, hpA]⟩, ⟨q, by simp [hq, hqA]⟩⟩

theorem bgh_isCut_compl {S A : Finset V} (h : IsCut S A) : IsCut S Aᶜ := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h
  simp only [Finset.mem_inter, Finset.mem_sdiff] at hp hq
  exact bgh_isCut_of hq.1 (by simp [hq.2]) hp.2 (by simp [hp.1])

theorem bgh_isMincut_compl {G : WGraph V} {S A : Finset V} (h : IsMincut G S A) :
    IsMincut G S Aᶜ :=
  ⟨bgh_isCut_compl h.1, fun B hB => by rw [bgh_cap_compl]; exact h.2 B hB⟩

theorem bgh_uncross {G : WGraph V} {S A B : Finset V} (hA : IsMincut G S A)
    (hB : IsMincut G S B) (h1 : IsCut S (A ∩ B)) (h2 : IsCut S (A ∪ B)) :
    IsMincut G S (A ∩ B) ∧ IsMincut G S (A ∪ B) := by
  have := bgh_cap_submod G A B
  have a1 := hA.2 _ h1
  have a2 := hA.2 _ h2
  have b1 := hB.2 _ h1
  have b2 := hB.2 _ h2
  refine ⟨⟨h1, fun C hC => ?_⟩, ⟨h2, fun C hC => ?_⟩⟩
  · have := hA.2 C hC
    have := hB.2 C hC
    omega
  · have := hA.2 C hC
    have := hB.2 C hC
    omega

end CutBasics

section XY
variable {V : Type} [Fintype V] [DecidableEq V]

theorem bgh_isCut_sep {S B : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (h : ¬ (x ∈ B ↔ y ∈ B)) : IsCut S B := by
  by_cases h1 : x ∈ B
  · exact bgh_isCut_of hx h1 hy (fun h2 => h ⟨fun _ => h2, fun _ => h1⟩)
  · have h2 : y ∈ B := by
      by_contra h2
      exact h ⟨fun h' => absurd h' h1, fun h' => absurd h' h2⟩
    exact bgh_isCut_of hy h2 hx h1

theorem bgh_isCut_pair {B : Finset V} {x y : V} (h : IsCut {x, y} B) : ¬ (x ∈ B ↔ y ∈ B) := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hp hq
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  rcases hp2 with rfl | rfl <;> rcases hq1 with rfl | rfl <;> tauto

variable {N : Type} [Fintype N]

theorem bgh_terms_eq {G : WGraph V} {μ : Finset V} {K : Carcass V N} (hK : IsSkeleton G μ K)
    {a d : N} {x : V} (hx : x ∈ K.terms a) (hx' : x ∈ K.terms d) : a = d := by
  obtain ⟨s, -, hs⟩ := hK.2.2.2.1 a ⟨x, hx⟩
  obtain ⟨s', -, hs'⟩ := hK.2.2.2.1 d ⟨x, hx'⟩
  refine hK.2.2.2.2.2.1 a d ⟨x, hx⟩ ?_
  rw [hs] at hx
  rw [hs'] at hx'
  rw [hs, hs']
  simp only [Finset.mem_filter] at hx hx'
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun A hA => ?_⟩
    have h1 := hx.2 A hA
    have h2 := hx'.2 A hA
    have h3 := h A hA
    tauto
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun A hA => ?_⟩
    have h1 := hx.2 A hA
    have h2 := hx'.2 A hA
    have h3 := h A hA
    tauto

theorem bgh_exists_sep {G : WGraph V} {μ : Finset V} {K : Carcass V N} (hK : IsSkeleton G μ K)
    {a b : N} (hab : a ≠ b) {x y : V} (hx : x ∈ K.terms a) (hy : y ∈ K.terms b) :
    ∃ D, IsMincut G μ D ∧ ¬ (x ∈ D ↔ y ∈ D) := by
  by_contra hcon
  push_neg at hcon
  apply hab
  obtain ⟨s, -, hs⟩ := hK.2.2.2.1 a ⟨x, hx⟩
  obtain ⟨s', -, hs'⟩ := hK.2.2.2.1 b ⟨y, hy⟩
  refine hK.2.2.2.2.2.1 a b ⟨x, hx⟩ ?_
  rw [hs] at hx
  rw [hs'] at hy
  rw [hs, hs']
  simp only [Finset.mem_filter] at hx hy
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun A hA => ?_⟩
    have h1 := hx.2 A hA
    have h2 := hy.2 A hA
    have h3 := h A hA
    have h4 := hcon A hA
    tauto
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun A hA => ?_⟩
    have h1 := hx.2 A hA
    have h2 := hy.2 A hA
    have h3 := h A hA
    have h4 := hcon A hA
    tauto

theorem bgh_xy_iff {G : WGraph V} {μ : Finset V} {K : Carcass V N} (hK : IsSkeleton G μ K)
    {a b : N} (hab : a ≠ b) {x y : V} (hx : x ∈ K.terms a) (hy : y ∈ K.terms b) (B : Finset V) :
    IsMincut G {x, y} B ↔ (IsMincut G μ B ∧ ¬ (x ∈ B ↔ y ∈ B)) := by
  have hxμ : x ∈ μ := hK.2.1 a hx
  have hyμ : y ∈ μ := hK.2.1 b hy
  have pairCut : ∀ E : Finset V, ¬ (x ∈ E ↔ y ∈ E) → IsCut {x, y} E := fun E hE =>
    bgh_isCut_sep (by simp) (by simp) hE
  constructor
  · intro hB
    have hsep := bgh_isCut_pair hB.1
    obtain ⟨D, hD, hDsep⟩ := bgh_exists_sep hK hab hx hy
    refine ⟨⟨bgh_isCut_sep hxμ hyμ hsep, fun E hE => ?_⟩, hsep⟩
    exact (hB.2 D (pairCut D hDsep)).trans (hD.2 E hE)
  · rintro ⟨hB, hsep⟩
    exact ⟨pairCut B hsep, fun E hE => hB.2 E (bgh_isCut_sep hxμ hyμ (bgh_isCut_pair hE))⟩

end XY

section Sides
variable {N : Type} [Fintype N]

theorem bgh_reach_del (H : SimpleGraph N) (u w : N) : ∀ {p q : N}, H.Walk p q →
    (H.deleteEdges {s(u, w)}).Reachable p q ∨ (H.deleteEdges {s(u, w)}).Reachable p u ∨
      (H.deleteEdges {s(u, w)}).Reachable p w := by
  intro p q walk
  induction walk with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons p p2 q h _ ih =>
    by_cases he : s(p, p2) = s(u, w)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl (SimpleGraph.Reachable.refl _))
      · exact Or.inr (Or.inr (SimpleGraph.Reachable.refl _))
    · have hadj : (H.deleteEdges {s(u, w)}).Adj p p2 := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨h, by simpa using he⟩
      rcases ih with h1 | h1 | h1
      · exact Or.inl (hadj.reachable.trans h1)
      · exact Or.inr (Or.inl (hadj.reachable.trans h1))
      · exact Or.inr (Or.inr (hadj.reachable.trans h1))

theorem bgh_two (H : SimpleGraph N) (hc : ∀ p q, H.Reachable p q) (u w p : N) :
    (H.deleteEdges {s(u, w)}).Reachable p u ∨ (H.deleteEdges {s(u, w)}).Reachable p w := by
  obtain ⟨walk⟩ := hc p u
  rcases bgh_reach_del H u w walk with h | h | h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

theorem bgh_three (H : SimpleGraph N) (hc : ∀ p q, H.Reachable p q) (u w p q r : N) :
    (H.deleteEdges {s(u, w)}).Reachable p q ∨ (H.deleteEdges {s(u, w)}).Reachable q r ∨
      (H.deleteEdges {s(u, w)}).Reachable p r := by
  rcases bgh_two H hc u w p with hp | hp <;> rcases bgh_two H hc u w q with hq | hq <;>
    rcases bgh_two H hc u w r with hr | hr
  · exact Or.inl (hp.trans hq.symm)
  · exact Or.inl (hp.trans hq.symm)
  · exact Or.inr (Or.inr (hp.trans hr.symm))
  · exact Or.inr (Or.inl (hq.trans hr.symm))
  · exact Or.inr (Or.inl (hq.trans hr.symm))
  · exact Or.inr (Or.inr (hp.trans hr.symm))
  · exact Or.inl (hp.trans hq.symm)
  · exact Or.inl (hp.trans hq.symm)

theorem bgh_sides {H : SimpleGraph N} (hH : H.Connected) {C : Set (Sym2 N)}
    (hC : IsCanonicalCut H C) (p q r : N) :
    SameSide H C p q ∨ SameSide H C q r ∨ SameSide H C p r := by
  unfold SameSide
  rcases hC with ⟨e, -, rfl⟩ | ⟨e₁, e₂, he₁, -, -, hcyc, -, rfl⟩
  · induction e using Sym2.ind with
    | _ u w => exact bgh_three H (fun p q => hH.preconnected p q) u w p q r
  · have hnb : ¬ H.IsBridge e₁ := by
      rw [SimpleGraph.isBridge_iff_forall_cycle_notMem he₁]
      obtain ⟨u, cyc, hcy, h1, -⟩ := hcyc
      intro h
      exact h cyc hcy h1
    have hc1 : ∀ p q, (H.deleteEdges {e₁}).Reachable p q := by
      induction e₁ using Sym2.ind with
      | _ u₁ w₁ =>
        rw [SimpleGraph.isBridge_iff, not_not] at hnb
        have aux : ∀ p, (H.deleteEdges {s(u₁, w₁)}).Reachable p u₁ := by
          intro p
          rcases bgh_two H (fun p q => hH.preconnected p q) u₁ w₁ p with h | h
          · exact h
          · exact h.trans hnb.symm
        intro p q
        exact (aux p).trans (aux q).symm
    have hset : ({e₁, e₂} : Set (Sym2 N)) = {e₁} ∪ {e₂} :=
      Set.insert_eq _ _
    rw [hset, ← SimpleGraph.deleteEdges_deleteEdges]
    induction e₂ using Sym2.ind with
    | _ u w => exact bgh_three _ hc1 u w p q r

variable {V : Type} [Fintype V] [DecidableEq V]

theorem bgh_mem_iff {G : WGraph V} {μ : Finset V} {K : Carcass V N} (hK : IsSkeleton G μ K)
    {A : Finset V} {C : Set (Sym2 N)} {c₀ : N}
    (hc₀ : sideTerms K C c₀ = ((A ∩ μ : Finset V) : Set V)) {d : N} {s : V}
    (hs : s ∈ K.terms d) : s ∈ A ↔ SameSide K.H C c₀ d := by
  constructor
  · intro h
    have h1 : s ∈ sideTerms K C c₀ := by
      rw [hc₀]
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨h, hK.2.1 d hs⟩)
    obtain ⟨d', hd', hs'⟩ := h1
    rw [bgh_terms_eq hK hs hs']
    exact hd'
  · intro h
    have h1 : s ∈ ((A ∩ μ : Finset V) : Set V) := by
      rw [← hc₀]
      exact ⟨d, h, hs⟩
    exact (Finset.mem_inter.mp (Finset.mem_coe.mp h1)).1

end Sides

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (hG : G.Connected) (μ : Finset V) (hμ : IsNode G μ) (hμ2 : 2 ≤ μ.card)
    {N : Type} [Fintype N] (K : Carcass V N) (hK : IsCarcass G μ K)
    (a b : N) (hab : a ≠ b) (x y : V) (hx : x ∈ K.terms a) (hy : y ∈ K.terms b) (T : Set N) (hT : IsABComp K a b T) :
    SameUnitSets G x y (compTerms K T) (compTerms K T) ∧
      ∀ T', IsABComp K a b T' → T' ≠ T →
        ∀ s ∈ compTerms K T, ∀ t ∈ compTerms K T', ¬ SameUnit G x y s t := by
  have hsk := hK.1
  have hiff := bgh_xy_iff hsk hab hx hy
  obtain ⟨c, hcne, rfl⟩ := hT
  constructor
  · rintro s ⟨d, hd, hs⟩ t ⟨d', hd', ht⟩ A hA
    obtain ⟨hAμ, hsep⟩ := (hiff A).1 hA
    obtain ⟨C, hC, -, c₀, hc₀⟩ := hsk.2.2.2.2.2.2.2.2.1 A hAμ
    have hxi := bgh_mem_iff hsk hc₀ hx
    have hyi := bgh_mem_iff hsk hc₀ hy
    have hsepC : SepCut K a b C := by
      refine ⟨hC, fun hab' => hsep ?_⟩
      rw [hxi, hyi]
      exact ⟨fun h => h.trans hab', fun h => h.trans hab'.symm⟩
    have h1 : SameSide K.H C c d := hd.1 C hsepC
    have h2 : SameSide K.H C c d' := hd'.1 C hsepC
    rw [bgh_mem_iff hsk hc₀ hs, bgh_mem_iff hsk hc₀ ht]
    exact ⟨fun h => h.trans (h1.symm.trans h2), fun h => h.trans (h2.symm.trans h1)⟩
  · rintro T' ⟨c', hc'ne, rfl⟩ hne s ⟨d, hd, hs⟩ t ⟨d', hd', ht⟩ hsame
    have hncc : ¬ ABEquiv K a b c c' := by
      intro hcc
      apply hne
      ext e
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun C hC => (hcc C hC).trans (h1 C hC), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun C hC => (hcc C hC).symm.trans (h1 C hC), h2⟩
    unfold ABEquiv at hncc
    rw [not_forall] at hncc
    obtain ⟨C, hncc⟩ := hncc
    rw [Classical.not_imp] at hncc
    obtain ⟨hsepC, hncc⟩ := hncc
    have h1 : SameSide K.H C c d := hd.1 C hsepC
    have h2 : SameSide K.H C c' d' := hd'.1 C hsepC
    have hdd : ¬ SameSide K.H C d d' := fun h => hncc (h1.trans (h.trans h2.symm))
    obtain ⟨A, hAμ, c₀, hc₀⟩ := hsk.2.2.2.2.2.2.2.1 C hsepC.1
    have hxi := bgh_mem_iff hsk hc₀ hx
    have hyi := bgh_mem_iff hsk hc₀ hy
    have hsi := bgh_mem_iff hsk hc₀ hs
    have hti := bgh_mem_iff hsk hc₀ ht
    have hxy : ¬ (x ∈ A ↔ y ∈ A) := by
      rw [hxi, hyi]
      intro h
      rcases bgh_sides hsk.1.1 hsepC.1 c₀ a b with h3 | h3 | h3
      · exact hsepC.2 (h3.symm.trans (h.1 h3))
      · exact hsepC.2 h3
      · exact hsepC.2 ((h.2 h3).symm.trans h3)
    have hst : ¬ (s ∈ A ↔ t ∈ A) := by
      rw [hsi, hti]
      intro h
      rcases bgh_sides hsk.1.1 hsepC.1 c₀ d d' with h3 | h3 | h3
      · exact hdd (h3.symm.trans (h.1 h3))
      · exact hdd h3
      · exact hdd ((h.2 h3).symm.trans h3)
    exact hst (hsame A ((hiff A).2 ⟨hAμ, hxy⟩))
