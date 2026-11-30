-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.legal_construction_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:29:31.1686+00:00
-- url     : https://prove2.me/submissions/6a20687c-cf0f-4c27-be88-ddb09b20e9dc

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace LCAux
open ChenCapacityTerminals.Exact

section Part
variable (G : Network) (τ : ℝ)

def mreach (P : Parts) (A B : Finset ℕ) : Prop :=
  quotientReach G τ P A B ∧ quotientReach G τ P B A

noncomputable def Mg (P : Parts) (A : Finset ℕ) : Finset ℕ := (sccParts G τ P A).biUnion id

lemma mem_scc {P : Parts} {A B : Finset ℕ} :
    B ∈ sccParts G τ P A ↔ B ∈ P ∧ mreach G τ P A B := by
  classical
  unfold sccParts mreach
  simp [Finset.mem_filter]

lemma mreach_refl (P : Parts) (A : Finset ℕ) : mreach G τ P A A :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

lemma mreach_symm {P : Parts} {A B : Finset ℕ} (h : mreach G τ P A B) : mreach G τ P B A :=
  ⟨h.2, h.1⟩

lemma mreach_trans {P : Parts} {A B C : Finset ℕ} (h : mreach G τ P A B)
    (h' : mreach G τ P B C) : mreach G τ P A C :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

lemma mergeRound_eq (P : Parts) : mergeRound G τ P = P.image (Mg G τ P) := rfl

lemma partition_eq {V : Finset ℕ} {P : Parts} (hP : Partition V P) {A B : Finset ℕ}
    (hA : A ∈ P) (hB : B ∈ P) {x : ℕ} (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra h
  exact Finset.disjoint_left.1 (hP.2.2 A hA B hB h) hxA hxB

lemma partition_exists {V : Finset ℕ} {P : Parts} (hP : Partition V P) {x : ℕ}
    (hx : x ∈ V) : ∃ A ∈ P, x ∈ A := by
  have := hP.2.1 ▸ hx
  simpa using this

lemma partition_sub {V : Finset ℕ} {P : Parts} (hP : Partition V P) {A : Finset ℕ}
    (hA : A ∈ P) : A ⊆ V := (hP.1 A hA).2

lemma self_sub_Mg {P : Parts} {A : Finset ℕ} (hA : A ∈ P) : A ⊆ Mg G τ P A := by
  intro x hx
  unfold Mg
  simp only [Finset.mem_biUnion, id]
  exact ⟨A, (mem_scc G τ).2 ⟨hA, mreach_refl G τ P A⟩, hx⟩

lemma scc_of_meet {V : Finset ℕ} {P : Parts} (hP : Partition V P) {A B : Finset ℕ}
    (hB : B ∈ P) {x : ℕ} (hxB : x ∈ B) (hxM : x ∈ Mg G τ P A) :
    B ∈ sccParts G τ P A := by
  unfold Mg at hxM
  simp only [Finset.mem_biUnion, id] at hxM
  obtain ⟨B', hB', hx'⟩ := hxM
  have hB'P := ((mem_scc G τ).1 hB').1
  rw [partition_eq hP hB hB'P hxB hx']
  exact hB'

lemma sub_Mg_iff {V : Finset ℕ} {P : Parts} (hP : Partition V P) {A B : Finset ℕ}
    (hB : B ∈ P) : B ⊆ Mg G τ P A ↔ mreach G τ P A B := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (hP.1 B hB).1
    exact ((mem_scc G τ).1 (scc_of_meet G τ hP hB hx (h hx))).2
  · intro h x hx
    unfold Mg
    simp only [Finset.mem_biUnion, id]
    exact ⟨B, (mem_scc G τ).2 ⟨hB, h⟩, hx⟩

lemma Mg_eq_of_mreach {P : Parts} {A A' : Finset ℕ} (h : mreach G τ P A A') :
    Mg G τ P A = Mg G τ P A' := by
  have : sccParts G τ P A = sccParts G τ P A' := by
    ext B
    rw [mem_scc, mem_scc]
    constructor
    · rintro ⟨hB, hAB⟩; exact ⟨hB, mreach_trans G τ (mreach_symm G τ h) hAB⟩
    · rintro ⟨hB, hAB⟩; exact ⟨hB, mreach_trans G τ h hAB⟩
  unfold Mg; rw [this]

lemma Mg_sub {V : Finset ℕ} {P : Parts} (hP : Partition V P) (A : Finset ℕ) :
    Mg G τ P A ⊆ V := by
  intro x hx
  unfold Mg at hx
  simp only [Finset.mem_biUnion, id] at hx
  obtain ⟨B, hB, hx⟩ := hx
  exact partition_sub hP ((mem_scc G τ).1 hB).1 hx

lemma partition_mergeRound {V : Finset ℕ} {P : Parts} (hP : Partition V P) :
    Partition V (mergeRound G τ P) := by
  rw [mergeRound_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨x, hx⟩ := (hP.1 A hA).1
    exact ⟨⟨x, self_sub_Mg G τ hA hx⟩, Mg_sub G τ hP A⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨C, ⟨A, hA, rfl⟩, hx⟩; exact Mg_sub G τ hP A hx
    · intro hx
      obtain ⟨A, hA, hxA⟩ := partition_exists hP hx
      exact ⟨_, ⟨A, hA, rfl⟩, self_sub_Mg G τ hA hxA⟩
  · intro C hC C' hC' hne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hC'
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨B, hB, hxB⟩ := partition_exists hP (Mg_sub G τ hP A hx)
    have h1 := ((mem_scc G τ).1 (scc_of_meet G τ hP hB hxB hx)).2
    have h2 := ((mem_scc G τ).1 (scc_of_meet G τ hP hB hxB hx')).2
    exact hne (Mg_eq_of_mreach G τ (mreach_trans G τ h1 (mreach_symm G τ h2)))

/-- The part of `mergeRound P` containing a part `A` of `P` is `Mg A`. -/
lemma mem_mergeRound {P : Parts} {A : Finset ℕ} (hA : A ∈ P) :
    Mg G τ P A ∈ mergeRound G τ P := Finset.mem_image.2 ⟨A, hA, rfl⟩

end Part

section Seq
variable (G : Network) (τ : ℝ)

noncomputable def P0 : Parts := G.vertices.image (fun v => ({v} : Finset ℕ))

noncomputable def Ps (i : ℕ) : Parts := (mergeRound G τ)^[i] (P0 G)

lemma Ps_zero : Ps G τ 0 = P0 G := rfl

lemma Ps_succ (i : ℕ) : Ps G τ (i + 1) = mergeRound G τ (Ps G τ i) := by
  unfold Ps; rw [Function.iterate_succ_apply']

lemma partition_P0 : Partition G.vertices (P0 G) := by
  unfold P0
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hA
    exact ⟨⟨v, by simp⟩, by simpa using hv⟩
  · ext x; simp
  · intro A hA B hB hne
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hB
    simp only [Finset.disjoint_singleton]
    intro h; exact hne (by rw [h])

lemma partition_Ps (i : ℕ) : Partition G.vertices (Ps G τ i) := by
  induction i with
  | zero => exact partition_P0 G
  | succ i ih => rw [Ps_succ]; exact partition_mergeRound G τ ih

lemma coarsen1 {i : ℕ} {A : Finset ℕ} (hA : A ∈ Ps G τ i) :
    ∃ B ∈ Ps G τ (i + 1), A ⊆ B := by
  rw [Ps_succ]; exact ⟨_, mem_mergeRound G τ hA, self_sub_Mg G τ hA⟩

lemma coarsen {i j : ℕ} (hij : i ≤ j) {A : Finset ℕ} (hA : A ∈ Ps G τ i) :
    ∃ B ∈ Ps G τ j, A ⊆ B := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨A, hA, le_rfl⟩
  | succ j _ ih =>
    obtain ⟨B, hB, hAB⟩ := ih
    obtain ⟨B', hB', hBB'⟩ := coarsen1 G τ hB
    exact ⟨B', hB', hAB.trans hBB'⟩

lemma part_nonempty {i : ℕ} {A : Finset ℕ} (hA : A ∈ Ps G τ i) : A.Nonempty :=
  ((partition_Ps G τ i).1 A hA).1

/-- The unique part of round `j ≥ i` containing a part of round `i`. -/
lemma coarsen_unique {i j : ℕ} (hij : i ≤ j) {A B : Finset ℕ} (hA : A ∈ Ps G τ i)
    (hB : B ∈ Ps G τ j) {x : ℕ} (hxA : x ∈ A) (hxB : x ∈ B) : A ⊆ B := by
  obtain ⟨B', hB', hAB'⟩ := coarsen G τ hij hA
  rw [partition_eq (partition_Ps G τ j) hB hB' hxB (hAB' hxA)]
  exact hAB'

lemma persist {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) {A : Finset ℕ}
    (ha : A ∈ Ps G τ a) (hc : A ∈ Ps G τ c) : A ∈ Ps G τ b := by
  obtain ⟨x, hx⟩ := part_nonempty G τ ha
  obtain ⟨B, hB, hAB⟩ := coarsen G τ hab ha
  have hBA := coarsen_unique G τ hbc hB hc (hAB hx) hx
  rwa [Finset.Subset.antisymm hAB hBA]

end Seq

section Rounds
variable (G : Network) (τ : ℝ)

lemma card_mergeRound_lt {V : Finset ℕ} {P : Parts} (hP : Partition V P)
    (h : (mergeRound G τ P \ P).Nonempty) : (mergeRound G τ P).card < P.card := by
  rw [mergeRound_eq]
  rcases (Finset.card_image_le (s := P) (f := Mg G τ P)).lt_or_eq with h1 | h1
  · exact h1
  exfalso
  have hinj := Finset.card_image_iff.1 h1
  obtain ⟨C, hC⟩ := h
  rw [Finset.mem_sdiff] at hC
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hC.1
  apply hC.2
  have : Mg G τ P A = A := by
    apply Finset.Subset.antisymm _ (self_sub_Mg G τ hA)
    intro x hx
    unfold Mg at hx
    simp only [Finset.mem_biUnion, id] at hx
    obtain ⟨B, hB, hxB⟩ := hx
    have hB' := (mem_scc G τ).1 hB
    have : B = A := hinj hB'.1 hA (Mg_eq_of_mreach G τ (mreach_symm G τ hB'.2))
    rwa [← this]
  change Mg G τ P A ∈ P
  rwa [this]

lemma newSources_sub (P : Parts) : newSources G τ P ⊆ mergeRound G τ P \ P := by
  classical
  intro C hC
  unfold newSources at hC
  rw [Finset.mem_filter] at hC
  exact Finset.mem_sdiff.2 ⟨hC.1, hC.2.1⟩

lemma exists_stop (k : ℕ) : ∃ i, 1 ≤ i ∧ (newSources G τ (Ps G τ (i - 1))).card ≤ k := by
  by_contra hcon
  push Not at hcon
  have key : ∀ i, (Ps G τ i).card + i ≤ (Ps G τ 0).card := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := hcon (i + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h1
      have hne : (newSources G τ (Ps G τ i)).Nonempty :=
        Finset.card_pos.1 (by omega)
      have := card_mergeRound_lt G τ (partition_Ps G τ i)
        (hne.mono (newSources_sub G τ _))
      rw [Ps_succ]; omega
  have := key ((Ps G τ 0).card + 1)
  omega

end Rounds

section Rep
variable (G : Network) (τ : ℝ)

def genuine (C : Finset ℕ) : Prop := ∃ i, C ∈ Ps G τ (i + 1) ∧ C ∉ Ps G τ i

open Classical in
noncomputable def gi (C : Finset ℕ) : ℕ := if h : genuine G τ C then Nat.find h else 0

noncomputable def childrenOf (C : Finset ℕ) : Parts :=
  by classical exact (Ps G τ (gi G τ C)).filter (· ⊆ C)

open Classical in
noncomputable def heavyOf (C : Finset ℕ) : Finset ℕ :=
  if h : (childrenOf G τ C).Nonempty then
    Classical.choose (Finset.exists_max_image (childrenOf G τ C) Finset.card h)
  else C

lemma gi_spec {C : Finset ℕ} (h : genuine G τ C) :
    C ∈ Ps G τ (gi G τ C + 1) ∧ C ∉ Ps G τ (gi G τ C) := by
  classical
  unfold gi; rw [dif_pos h]; exact Nat.find_spec h

lemma gi_le {C : Finset ℕ} {i : ℕ} (hi : C ∈ Ps G τ (i + 1)) (hi' : C ∉ Ps G τ i) :
    gi G τ C ≤ i := by
  classical
  have h : genuine G τ C := ⟨i, hi, hi'⟩
  unfold gi; rw [dif_pos h]; exact Nat.find_min' h ⟨hi, hi'⟩

/-- the round index of a genuine union is unique -/
lemma gi_eq {C : Finset ℕ} {i : ℕ} (hi : C ∈ Ps G τ (i + 1)) (hi' : C ∉ Ps G τ i) :
    gi G τ C = i := by
  have h : genuine G τ C := ⟨i, hi, hi'⟩
  have h1 := gi_le G τ hi hi'
  obtain ⟨g1, g2⟩ := gi_spec G τ h
  by_contra hne
  have hlt : gi G τ C < i := lt_of_le_of_ne h1 hne
  exact hi' (persist G τ (by omega) (by omega) g1 hi)

lemma mem_childrenOf {C B : Finset ℕ} :
    B ∈ childrenOf G τ C ↔ B ∈ Ps G τ (gi G τ C) ∧ B ⊆ C := by
  classical
  unfold childrenOf; rw [Finset.mem_filter]

lemma childrenOf_nonempty {C : Finset ℕ} (h : genuine G τ C) :
    (childrenOf G τ C).Nonempty := by
  obtain ⟨g1, _⟩ := gi_spec G τ h
  rw [Ps_succ, mergeRound_eq] at g1
  obtain ⟨A, hA, hAC⟩ := Finset.mem_image.1 g1
  exact ⟨A, (mem_childrenOf G τ).2 ⟨hA, hAC ▸ self_sub_Mg G τ hA⟩⟩

lemma heavy_spec {C : Finset ℕ} (h : genuine G τ C) :
    heavyOf G τ C ∈ childrenOf G τ C ∧
      ∀ B ∈ childrenOf G τ C, B.card ≤ (heavyOf G τ C).card := by
  classical
  have hn := childrenOf_nonempty G τ h
  unfold heavyOf; rw [dif_pos hn]
  exact Classical.choose_spec (Finset.exists_max_image (childrenOf G τ C) Finset.card hn)

lemma heavy_card_lt {C : Finset ℕ} (h : genuine G τ C) :
    (heavyOf G τ C).card < C.card := by
  obtain ⟨hm, _⟩ := heavy_spec G τ h
  obtain ⟨hP, hsub⟩ := (mem_childrenOf G τ).1 hm
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, ?_⟩
  intro heq; rw [heq] at hP; exact (gi_spec G τ h).2 hP

noncomputable def rep (C : Finset ℕ) : ℕ :=
  by classical exact
  if h : genuine G τ C ∧ (heavyOf G τ C).card < C.card then rep (heavyOf G τ C)
  else if h' : C.Nonempty then C.min' h' else 0
termination_by C.card
decreasing_by exact h.2

lemma rep_genuine {C : Finset ℕ} (h : genuine G τ C) : rep G τ C = rep G τ (heavyOf G τ C) := by
  rw [rep]; simp only [dif_pos (And.intro h (heavy_card_lt G τ h))]

lemma rep_mem (n : ℕ) : ∀ C : Finset ℕ, C.card ≤ n → C.Nonempty → rep G τ C ∈ C := by
  induction n with
  | zero => intro C hC hne; exact absurd (Finset.card_pos.2 hne) (by omega)
  | succ n ih =>
    intro C hC hne
    by_cases h : genuine G τ C
    · rw [rep_genuine G τ h]
      obtain ⟨hm, _⟩ := heavy_spec G τ h
      obtain ⟨hP, hsub⟩ := (mem_childrenOf G τ).1 hm
      exact hsub (ih _ (by have := heavy_card_lt G τ h; omega) (part_nonempty G τ hP))
    · rw [rep]
      simp only [h, false_and, dif_neg, not_false_eq_true, dif_pos hne]
      exact Finset.min'_mem C hne

lemma rep_mem' {C : Finset ℕ} (hne : C.Nonempty) : rep G τ C ∈ C :=
  rep_mem G τ C.card C le_rfl hne

end Rep

section BFS
variable {α : Type} (E : α → α → Prop) (H : α)

def dE : ℕ → α → Prop
  | 0, B => B = H
  | k + 1, B => ∃ A, dE k A ∧ E A B

lemma rtg_dE {B : α} (h : Relation.ReflTransGen E H B) : ∃ k, dE E H k B := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hab ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, _, hk, hab⟩

lemma bfs_measure (K : Set α) (hK : ∀ B ∈ K, Relation.ReflTransGen E H B) :
    ∃ f : α → ℕ, ∀ B ∈ K, B ≠ H → ∃ A, f A < f B ∧ E A B := by
  classical
  refine ⟨fun B => if h : ∃ k, dE E H k B then Nat.find h else 0, ?_⟩
  intro B hB hne
  have h := rtg_dE E H (hK B hB)
  simp only [dif_pos h]
  obtain ⟨k, hk⟩ : ∃ k, Nat.find h = k + 1 := by
    rcases hfk : Nat.find h with _ | k
    · have := Nat.find_spec h; rw [hfk] at this; exact absurd this hne
    · exact ⟨k, rfl⟩
  have hs := Nat.find_spec h
  rw [hk] at hs
  obtain ⟨A, hA, hAB⟩ := hs
  have hA' : ∃ k, dE E H k A := ⟨k, hA⟩
  refine ⟨A, ?_, hAB⟩
  simp only [dif_pos hA']
  have := Nat.find_min' hA' hA
  omega

end BFS

section Join
variable (G : Network) (τ : ℝ)

lemma genuine_repr {C : Finset ℕ} (h : genuine G τ C) :
    ∃ A0 ∈ Ps G τ (gi G τ C), C = Mg G τ (Ps G τ (gi G τ C)) A0 := by
  obtain ⟨g1, _⟩ := gi_spec G τ h
  rw [Ps_succ, mergeRound_eq] at g1
  obtain ⟨A, hA, hAC⟩ := Finset.mem_image.1 g1
  exact ⟨A, hA, hAC.symm⟩

lemma join_exists {C : Finset ℕ} (h : genuine G τ C) :
    ∃ edges : List (ℕ × Finset ℕ),
      LegalJoin G τ (rep G τ) ⟨C, childrenOf G τ C, heavyOf G τ C, edges⟩ := by
  classical
  set P := Ps G τ (gi G τ C) with hPdef
  have hPpart : Partition G.vertices P := partition_Ps G τ _
  obtain ⟨A0, hA0, hC⟩ := genuine_repr G τ h
  set K := childrenOf G τ C with hKdef
  have memK : ∀ B, B ∈ K ↔ B ∈ P ∧ mreach G τ P A0 B := by
    intro B
    rw [hKdef, mem_childrenOf]
    constructor
    · rintro ⟨hB, hsub⟩; exact ⟨hB, (sub_Mg_iff G τ hPpart hB).1 (hC ▸ hsub)⟩
    · rintro ⟨hB, hm⟩; exact ⟨hB, hC ▸ (sub_Mg_iff G τ hPpart hB).2 hm⟩
  obtain ⟨hHK, hHmax⟩ := heavy_spec G τ h
  set Hv := heavyOf G τ C with hHv
  have hpartC : Partition C K := by
    refine ⟨?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨hBP, hsub⟩ := (mem_childrenOf G τ).1 hB
      exact ⟨part_nonempty G τ hBP, hsub⟩
    · ext x
      simp only [Finset.mem_biUnion, id]
      constructor
      · rintro ⟨B, hB, hx⟩; exact ((mem_childrenOf G τ).1 hB).2 hx
      · intro hx
        have hx' := hx
        rw [hC] at hx'
        unfold Mg at hx'
        simp only [Finset.mem_biUnion, id] at hx'
        obtain ⟨B, hB, hxB⟩ := hx'
        exact ⟨B, (memK B).2 ((mem_scc G τ).1 hB), hxB⟩
    · intro A hA B hB hne
      exact hPpart.2.2 A ((memK A).1 hA).1 B ((memK B).1 hB).1 hne
  have hcard : 2 ≤ K.card := by
    by_contra hlt
    push Not at hlt
    have hK1 : K = {Hv} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨hHK, fun B hB => ?_⟩
      exact Finset.card_le_one.1 (by omega) B hB Hv hHK
    have : C = Hv := by
      have := hpartC.2.1
      rw [hK1] at this
      simpa using this.symm
    have hHP := ((memK Hv).1 hHK).1
    rw [← this] at hHP
    exact (gi_spec G τ h).2 hHP
  -- reachability inside K
  let E : Finset ℕ → Finset ℕ → Prop := fun X Y => X ∈ K ∧ Y ∈ K ∧ quotientEdge G τ X Y
  have hreachK : ∀ B ∈ K, Relation.ReflTransGen E Hv B := by
    have gen : ∀ Y, quotientReach G τ P Hv Y → quotientReach G τ P Y Hv →
        Relation.ReflTransGen E Hv Y := by
      intro Y h1 h2
      induction h1 with
      | refl => exact Relation.ReflTransGen.refl
      | @tail X Y' hHX hXY ih =>
        have hXH : quotientReach G τ P X Hv :=
          Relation.ReflTransGen.head hXY h2
        have hmH := ((memK Hv).1 hHK).2
        have hXK : X ∈ K := (memK X).2 ⟨hXY.1,
          mreach_trans G τ hmH ⟨hHX, hXH⟩⟩
        have hYK : Y' ∈ K := (memK Y').2 ⟨hXY.2.1,
          mreach_trans G τ hmH ⟨hHX.tail hXY, h2⟩⟩
        exact (ih hXH).tail ⟨hXK, hYK, hXY.2.2⟩
    intro B hB
    have hm : mreach G τ P Hv B :=
      mreach_trans G τ (mreach_symm G τ ((memK Hv).1 hHK).2) ((memK B).1 hB).2
    exact gen B hm.1 hm.2
  obtain ⟨f, hf⟩ := bfs_measure E Hv {B | B ∈ K} hreachK
  have hpred : ∀ B ∈ K \ {Hv}, ∃ A u, f A < f B ∧ E A B ∧ u ∈ A ∧ τ < weight G {u} B := by
    intro B hB
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hB
    obtain ⟨A, hfA, hE⟩ := hf B hB.1 hB.2
    obtain ⟨u, hu, hw⟩ := hE.2.2.2
    exact ⟨A, u, hfA, hE, hu, hw⟩
  choose! pa wu hpa using hpred
  refine ⟨(K \ {Hv}).toList.map (fun B => (wu B, B)), ?_⟩
  refine ⟨hcard, hpartC, hHK, hHmax, rep_genuine G τ h, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_map]
    have : (Prod.snd ∘ fun B => (wu B, B)) = id := rfl
    rw [this, List.map_id]; exact Finset.nodup_toList _
  · simp only [List.map_map]
    have : (Prod.snd ∘ fun B => (wu B, B)) = id := rfl
    rw [this, List.map_id, Finset.toList_toFinset]
  · intro u B hmem
    simp only [List.mem_map, Finset.mem_toList] at hmem
    obtain ⟨B', hB', heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨_, hE, hu, hw⟩ := hpa B' hB'
    exact ⟨pa B', hE.1, hu, hE.2.2.1, hw⟩
  · intro B hB
    induction hn : f B using Nat.strong_induction_on generalizing B with
    | _ n ih =>
      by_cases hBH : B = Hv
      · rw [hBH]
      · have hB' : B ∈ K \ {Hv} := by simp [hB, hBH]
        obtain ⟨hlt, hE, hu, _⟩ := hpa B hB'
        have := ih (f (pa B)) (hn ▸ hlt) (pa B) hE.1 rfl
        refine this.tail ⟨wu B, ?_, hu⟩
        simp only [List.mem_map, Finset.mem_toList]
        exact ⟨B, hB', rfl⟩

end Join

section Guide
variable (G : Network) (τ : ℝ)

structure PreOK (c : Construction) : Prop where
  rounds_pos : 1 ≤ c.rounds
  parts : c.partitions = Ps G τ
  repr : c.representative = rep G τ
  joins_legal : ∀ j ∈ c.joins, LegalJoin G τ c.representative j ∧
    ∃ i < c.rounds, j.parent ∈ c.partitions (i + 1) ∧ j.parent ∉ c.partitions i ∧
      j.children = (c.partitions i).filter (fun C => C ⊆ j.parent)
  joins_nodup : (c.joins.map JoinGuide.parent).Nodup
  joins_all : ∀ i < c.rounds, ∀ C ∈ c.partitions (i + 1), C ∉ c.partitions i →
    ∃ j ∈ c.joins, j.parent = C
  fe_nodup : (c.finalEdges.map Prod.snd).Nodup
  fe_eq : (c.finalEdges.map Prod.snd).toFinset = c.partitions c.rounds \ c.finalSources G τ
  fe_wit : ∀ u Q, (u, Q) ∈ c.finalEdges → ∃ A ∈ c.partitions (c.rounds - 1),
    ∃ C ∈ c.partitions (c.rounds - 1),
      u ∈ A ∧ Disjoint A Q ∧ C ⊆ Q ∧ τ < weight G {u} C

lemma mem_guide (c : Construction) (w u : ℕ) :
    (w, u) ∈ c.guide G τ ↔
      (∃ j ∈ c.joins, ∃ e ∈ j.edges, e.1 = w ∧ c.representative e.2 = u) ∨
      (∃ e ∈ c.finalEdges, e.1 = w ∧ c.representative e.2 = u) ∨
      (∃ Q ∈ c.finalSources G τ, dummy G = w ∧ c.representative Q = u) := by
  unfold Construction.guide
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Prod.mk.injEq]
  constructor
  · rintro ((⟨j, hj, e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩) | ⟨Q, hQ, h1, h2⟩)
    · exact Or.inl ⟨j, hj, e, he, h1, h2⟩
    · exact Or.inr (Or.inl ⟨e, he, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨Q, hQ, h1, h2⟩)
  · rintro (⟨j, hj, e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩ | ⟨Q, hQ, h1, h2⟩)
    · exact Or.inl (Or.inl ⟨j, hj, e, he, h1, h2⟩)
    · exact Or.inl (Or.inr ⟨e, he, h1, h2⟩)
    · exact Or.inr ⟨Q, hQ, h1, h2⟩

lemma mem_finalSources (c : Construction) (Q : Finset ℕ) :
    Q ∈ c.finalSources G τ ↔ Q ∈ c.partitions c.rounds ∧
      FinalSource G τ (c.partitions (c.rounds - 1)) Q := by
  classical
  unfold Construction.finalSources; rw [Finset.mem_filter]

variable {G τ}

lemma rep_part_mem {c : Construction} (h : PreOK G τ c) {i : ℕ} {N : Finset ℕ}
    (hN : N ∈ Ps G τ i) : c.representative N ∈ N := by
  rw [h.repr]; exact rep_mem' G τ (part_nonempty G τ hN)

lemma part_sub_V {i : ℕ} {N : Finset ℕ} (hN : N ∈ Ps G τ i) : N ⊆ G.vertices :=
  partition_sub (partition_Ps G τ i) hN

/-- the round of a join is the unique formation round of its parent -/
lemma join_round {c : Construction} (h : PreOK G τ c) {j : JoinGuide} (hj : j ∈ c.joins) :
    gi G τ j.parent < c.rounds ∧ j.parent ∈ Ps G τ (gi G τ j.parent + 1) ∧
      j.parent ∉ Ps G τ (gi G τ j.parent) ∧
      j.children = (Ps G τ (gi G τ j.parent)).filter (fun C => C ⊆ j.parent) := by
  obtain ⟨_, i, hi, h1, h2, h3⟩ := h.joins_legal j hj
  rw [h.parts] at h1 h2 h3
  rw [gi_eq G τ h1 h2]
  exact ⟨hi, h1, h2, h3⟩

lemma join_child {c : Construction} (h : PreOK G τ c) {j : JoinGuide} (hj : j ∈ c.joins)
    {B : Finset ℕ} : B ∈ j.children ↔ B ∈ Ps G τ (gi G τ j.parent) ∧ B ⊆ j.parent := by
  rw [(join_round h hj).2.2.2, Finset.mem_filter]

/-- the genuine union at round `k` containing a vertex has a join of round `k` -/
lemma join_of_new {c : Construction} (h : PreOK G τ c) {k : ℕ} (hk : k < c.rounds)
    {N : Finset ℕ} (hN : N ∈ Ps G τ (k + 1)) (hN' : N ∉ Ps G τ k) :
    ∃ j ∈ c.joins, j.parent = N ∧ gi G τ N = k := by
  have := h.joins_all k hk N (by rw [h.parts]; exact hN) (by rw [h.parts]; exact hN')
  obtain ⟨j, hj, rfl⟩ := this
  exact ⟨j, hj, rfl, gi_eq G τ hN hN'⟩

/-- Key chain lemma: once a nonheavy child is absorbed, no later part containing its
representative has the same representative. -/
lemma chain_rep {c : Construction} (h : PreOK G τ c) {j : JoinGuide} (hj : j ∈ c.joins)
    {B : Finset ℕ} (hB : B ∈ j.children) (hBH : B ≠ j.heavy) :
    ∀ k, gi G τ j.parent + 1 ≤ k → k ≤ c.rounds → ∀ N ∈ Ps G τ k,
      c.representative B ∈ N → c.representative N ≠ c.representative B := by
  obtain ⟨hlegal, -⟩ := h.joins_legal j hj
  obtain ⟨hr, hp1, hp2, -⟩ := join_round h hj
  obtain ⟨hBP, hBsub⟩ := (join_child h hj).1 hB
  have hrepB := rep_part_mem h hBP
  intro k hk1 hk2
  induction k, hk1 using Nat.le_induction with
  | base =>
    intro N hN hmem
    rw [partition_eq (partition_Ps G τ _) hN hp1 hmem (hBsub hrepB), hlegal.2.2.2.2.1]
    have hH := hlegal.2.2.1
    have hHP := ((join_child h hj).1 hH).1
    have hdisj := hlegal.2.1.2.2 _ hH _ hB (Ne.symm hBH)
    intro heq
    exact Finset.disjoint_left.1 hdisj (rep_part_mem h hHP) (heq ▸ hrepB)
  | succ k hk ih =>
    intro N hN hmem
    have hV : c.representative B ∈ G.vertices := part_sub_V hBP hrepB
    obtain ⟨N', hN', hmem'⟩ := partition_exists (partition_Ps G τ k) hV
    have ih' := ih (by omega) N' hN' hmem'
    by_cases hNk : N ∈ Ps G τ k
    · rw [partition_eq (partition_Ps G τ k) hNk hN' hmem hmem']; exact ih'
    · obtain ⟨j', hj', hpar, hgi⟩ := join_of_new h (by omega) hN hNk
      obtain ⟨hl', -⟩ := h.joins_legal j' hj'
      have hN'ch : N' ∈ j'.children := by
        rw [join_child h hj', hpar, hgi]
        exact ⟨hN', coarsen_unique G τ (by omega) hN' hN hmem' hmem⟩
      rw [← hpar, hl'.2.2.2.2.1]
      by_cases hHN : j'.heavy = N'
      · rw [hHN]; exact ih'
      · have hH := hl'.2.2.1
        have hHP := ((join_child h hj').1 hH).1
        have hdisj := hl'.2.1.2.2 _ hH _ hN'ch hHN
        intro heq
        exact Finset.disjoint_left.1 hdisj (rep_part_mem h hHP) (heq ▸ hmem')


lemma join_target {c : Construction} (h : PreOK G τ c) {j : JoinGuide} (hj : j ∈ c.joins)
    {e : ℕ × Finset ℕ} (he : e ∈ j.edges) : e.2 ∈ j.children ∧ e.2 ≠ j.heavy := by
  have h7 := (h.joins_legal j hj).1.2.2.2.2.2.2.1
  have : e.2 ∈ (j.edges.map Prod.snd).toFinset := by
    rw [List.mem_toFinset]; exact List.mem_map_of_mem he
  rw [h7, Finset.mem_sdiff, Finset.mem_singleton] at this
  exact this

lemma final_target {c : Construction} (h : PreOK G τ c) {e : ℕ × Finset ℕ}
    (he : e ∈ c.finalEdges) : e.2 ∈ Ps G τ c.rounds ∧ e.2 ∉ c.finalSources G τ := by
  have : e.2 ∈ (c.finalEdges.map Prod.snd).toFinset := by
    rw [List.mem_toFinset]; exact List.mem_map_of_mem he
  rw [h.fe_eq, Finset.mem_sdiff, h.parts] at this
  exact this

lemma source_part {c : Construction} (h : PreOK G τ c) {Q : Finset ℕ}
    (hQ : Q ∈ c.finalSources G τ) : Q ∈ Ps G τ c.rounds := by
  have := ((mem_finalSources G τ c Q).1 hQ).1
  rwa [h.parts] at this

lemma join_vs_part {c : Construction} (h : PreOK G τ c) {j : JoinGuide} (hj : j ∈ c.joins)
    {e : ℕ × Finset ℕ} (he : e ∈ j.edges) {k : ℕ} (hk1 : gi G τ j.parent + 1 ≤ k)
    (hk2 : k ≤ c.rounds) {N : Finset ℕ} (hN : N ∈ Ps G τ k)
    (heq : c.representative e.2 = c.representative N) : False := by
  obtain ⟨hB, hBH⟩ := join_target h hj he
  have := chain_rep h hj hB hBH k hk1 hk2 N hN (heq ▸ rep_part_mem h hN)
  exact this heq.symm

lemma join_join {c : Construction} (h : PreOK G τ c) {j j' : JoinGuide} (hj : j ∈ c.joins)
    (hj' : j' ∈ c.joins) {e e' : ℕ × Finset ℕ} (he : e ∈ j.edges) (he' : e' ∈ j'.edges)
    (hle : gi G τ j.parent ≤ gi G τ j'.parent)
    (heq : c.representative e.2 = c.representative e'.2) : e.1 = e'.1 := by
  obtain ⟨hB', -⟩ := join_target h hj' he'
  obtain ⟨hB'P, hB'sub⟩ := (join_child h hj').1 hB'
  rcases hle.lt_or_eq with hlt | hEq
  · exact (join_vs_part h hj he (by omega) (join_round h hj').1.le hB'P heq).elim
  · obtain ⟨hB, -⟩ := join_target h hj he
    obtain ⟨hBP, hBsub⟩ := (join_child h hj).1 hB
    rw [hEq] at hBP
    have hu' := rep_part_mem h hB'P
    have h2 : e.2 = e'.2 := partition_eq (partition_Ps G τ _) hBP hB'P (by rw [← heq]; exact rep_part_mem h hBP) hu'
    have hp1 := (join_round h hj).2.1
    have hp2 := (join_round h hj').2.1
    rw [hEq] at hp1
    have hpar : j.parent = j'.parent :=
      partition_eq (partition_Ps G τ _) hp1 hp2 (hBsub (h2 ▸ hu')) (hB'sub hu')
    have hjj : j = j' := List.inj_on_of_nodup_map h.joins_nodup hj hj' hpar
    subst hjj
    have hee : e = e' :=
      List.inj_on_of_nodup_map (h.joins_legal j hj).1.2.2.2.2.2.1 he he' h2
    rw [hee]

lemma unique_parent {c : Construction} (h : PreOK G τ c) (w w' u : ℕ)
    (h1 : (w, u) ∈ c.guide G τ) (h2 : (w', u) ∈ c.guide G τ) : w = w' := by
  rw [mem_guide] at h1 h2
  rcases h1 with ⟨j, hj, e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩ | ⟨Q, hQ, rfl, rfl⟩ <;>
  rcases h2 with ⟨j', hj', e', he', rfl, heq⟩ | ⟨e', he', rfl, heq⟩ | ⟨Q', hQ', rfl, heq⟩
  · rcases le_total (gi G τ j.parent) (gi G τ j'.parent) with hle | hle
    · exact join_join h hj hj' he he' hle heq.symm
    · exact (join_join h hj' hj he' he hle heq).symm
  · exact (join_vs_part h hj he (join_round h hj).1 le_rfl (final_target h he').1 heq.symm).elim
  · exact (join_vs_part h hj he (join_round h hj).1 le_rfl (source_part h hQ') heq.symm).elim
  · exact (join_vs_part h hj' he' (join_round h hj').1 le_rfl (final_target h he).1 heq).elim
  · have hP1 := (final_target h he).1
    have hP2 := (final_target h he').1
    have hu := rep_part_mem h hP2
    have h2 : e.2 = e'.2 := partition_eq (partition_Ps G τ _) hP1 hP2 (by first | (rw [← heq]; exact rep_part_mem h hP1) | (rw [heq]; exact rep_part_mem h hP1)) hu
    rw [List.inj_on_of_nodup_map h.fe_nodup he he' h2]
  · have hP1 := (final_target h he).1
    have hP2 := source_part h hQ'
    have hu := rep_part_mem h hP2
    have h2 : e.2 = Q' := partition_eq (partition_Ps G τ _) hP1 hP2 (by first | (rw [← heq]; exact rep_part_mem h hP1) | (rw [heq]; exact rep_part_mem h hP1)) hu
    exact ((final_target h he).2 (h2 ▸ hQ')).elim
  · exact (join_vs_part h hj' he' (join_round h hj').1 le_rfl (source_part h hQ) heq).elim
  · have hP1 := (final_target h he').1
    have hP2 := source_part h hQ
    have hu := rep_part_mem h hP2
    have h2 : e'.2 = Q := partition_eq (partition_Ps G τ _) hP1 hP2 (by first | (rw [← heq]; exact rep_part_mem h hP1) | (rw [heq]; exact rep_part_mem h hP1)) hu
    exact ((final_target h he').2 (h2 ▸ hQ)).elim
  · rfl


lemma join_edge_mem {c : Construction} {j : JoinGuide} (hj : j ∈ c.joins)
    {e : ℕ × Finset ℕ} (he : e ∈ j.edges) : (e.1, c.representative e.2) ∈ c.guide G τ :=
  (mem_guide G τ c _ _).2 (Or.inl ⟨j, hj, e, he, rfl, rfl⟩)

lemma reach_part {c : Construction} (h : PreOK G τ c) :
    ∀ k ≤ c.rounds, ∀ N ∈ Ps G τ k, ∀ v ∈ N,
      Relation.ReflTransGen (fun x y => (x, y) ∈ c.guide G τ) (c.representative N) v := by
  intro k
  induction k with
  | zero =>
    intro _ N hN v hv
    have h1 := rep_part_mem h hN
    rw [Ps_zero] at hN
    unfold P0 at hN
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hN
    rw [Finset.mem_singleton] at hv h1
    rw [h1, hv]
  | succ k ih =>
    intro hk N hN v hv
    by_cases hNk : N ∈ Ps G τ k
    · exact ih (by omega) N hNk v hv
    obtain ⟨j, hj, hpar, hgi⟩ := join_of_new h (by omega) hN hNk
    obtain ⟨hl, -⟩ := h.joins_legal j hj
    have hchild : ∀ B, B ∈ j.children → B ∈ Ps G τ k := by
      intro B hB
      have := ((join_child h hj).1 hB).1
      rwa [hpar, hgi] at this
    rw [← hpar, hl.2.2.2.2.1]
    have claim : ∀ B, Relation.ReflTransGen (childRelation j) j.heavy B →
        ∀ x ∈ B, x ∈ j.parent →
          Relation.ReflTransGen (fun x y => (x, y) ∈ c.guide G τ)
            (c.representative j.heavy) x := by
      intro B hB
      induction hB with
      | refl =>
        intro x hx _
        exact ih (by omega) _ (hchild _ hl.2.2.1) x hx
      | @tail A B' _ hAB ihA =>
        intro x hx _
        obtain ⟨u, he, hu⟩ := hAB
        obtain ⟨A', hA', huA', -⟩ := hl.2.2.2.2.2.2.2.1 u B' he
        have hupar : u ∈ j.parent := (hl.2.1.1 A' hA').2 huA'
        have h1 := ihA u hu hupar
        have h2 := join_edge_mem (G := G) (τ := τ) hj he
        have hB'ch := (join_target h hj he).1
        exact (h1.tail h2).trans (ih (by omega) B' (hchild B' hB'ch) x hx)
    have hvpar : v ∈ j.parent := hpar ▸ hv
    have := hl.2.1.2.1
    rw [← this] at hvpar
    simp only [Finset.mem_biUnion, id] at hvpar
    obtain ⟨B, hB, hvB⟩ := hvpar
    exact claim B (hl.2.2.2.2.2.2.2.2 B hB) v hvB (hpar ▸ hv)

open Classical in
noncomputable def mu (c : Construction) (Q : Finset ℕ) : ℕ :=
  ((c.partitions (c.rounds - 1)).filter (fun B => ∃ C ∈ c.partitions (c.rounds - 1),
    C ⊆ Q ∧ quotientReach G τ (c.partitions (c.rounds - 1)) B C)).card

lemma mu_lt {c : Construction} (h : PreOK G τ c) {Q Q' A C : Finset ℕ}
    (hQ : Q ∈ Ps G τ c.rounds) (hQ' : Q' ∈ Ps G τ c.rounds)
    (hA : A ∈ Ps G τ (c.rounds - 1)) (hC : C ∈ Ps G τ (c.rounds - 1))
    (hAQ' : A ⊆ Q') (hCQ : C ⊆ Q) (hdisj : Disjoint A Q) (hE : quotientEdge G τ A C) :
    mu (G := G) (τ := τ) c Q' < mu (G := G) (τ := τ) c Q := by
  classical
  set O := Ps G τ (c.rounds - 1) with hO
  have hOpart : Partition G.vertices O := partition_Ps G τ _
  have hround : Ps G τ c.rounds = mergeRound G τ O := by
    rw [hO, ← Ps_succ, Nat.sub_add_cancel h.rounds_pos]
  rw [hround, mergeRound_eq] at hQ hQ'
  obtain ⟨A1, hA1, rfl⟩ := Finset.mem_image.1 hQ'
  obtain ⟨C1, hC1, rfl⟩ := Finset.mem_image.1 hQ
  have hmA : mreach G τ O A1 A := (sub_Mg_iff G τ hOpart hA).1 hAQ'
  have hmC : mreach G τ O C1 C := (sub_Mg_iff G τ hOpart hC).1 hCQ
  rw [Mg_eq_of_mreach G τ hmA] at hAQ' ⊢
  rw [Mg_eq_of_mreach G τ hmC] at hCQ hdisj ⊢
  have hAC : quotientReach G τ O A C := Relation.ReflTransGen.single ⟨hA, hC, hE⟩
  unfold mu
  rw [h.parts]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨C, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨hC, C, hC, self_sub_Mg G τ hC, Relation.ReflTransGen.refl⟩
    · rw [Finset.mem_filter]
      rintro ⟨-, C', hC', hC'sub, hreach⟩
      have hm' := (sub_Mg_iff G τ hOpart hC').1 hC'sub
      have hmAC : mreach G τ O A C := ⟨hAC, hreach.trans hm'.2⟩
      have hCA : C ⊆ Mg G τ O A := (sub_Mg_iff G τ hOpart hC).2 hmAC
      rw [Mg_eq_of_mreach G τ hmAC] at hAQ'
      obtain ⟨x, hx⟩ := part_nonempty G τ hA
      exact Finset.disjoint_left.1 hdisj hx (hAQ' hx)
  · intro B hB
    rw [Finset.mem_filter] at hB ⊢
    obtain ⟨hBO, C', hC', hC'sub, hreach⟩ := hB
    have hm' := (sub_Mg_iff G τ hOpart hC').1 hC'sub
    exact ⟨hBO, C, hC, self_sub_Mg G τ hC, (hreach.trans hm'.2).trans hAC⟩

lemma reach_final {c : Construction} (h : PreOK G τ c) :
    ∀ n, ∀ Q ∈ Ps G τ c.rounds, mu (G := G) (τ := τ) c Q ≤ n →
      Relation.ReflTransGen (fun x y => (x, y) ∈ c.guide G τ) (dummy G)
        (c.representative Q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q hQ hmu
    by_cases hs : Q ∈ c.finalSources G τ
    · exact Relation.ReflTransGen.single
        ((mem_guide G τ c _ _).2 (Or.inr (Or.inr ⟨Q, hs, rfl, rfl⟩)))
    · have : Q ∈ (c.finalEdges.map Prod.snd).toFinset := by
        rw [h.fe_eq, Finset.mem_sdiff, h.parts]; exact ⟨hQ, hs⟩
      rw [List.mem_toFinset, List.mem_map] at this
      obtain ⟨e, he, rfl⟩ := this
      obtain ⟨A, hA, C, hC, hu, hdisj, hCQ, hw⟩ := h.fe_wit e.1 e.2 he
      rw [h.parts] at hA hC
      have huV : e.1 ∈ G.vertices := part_sub_V hA hu
      obtain ⟨Q', hQ', huQ'⟩ := partition_exists (partition_Ps G τ c.rounds) huV
      have hAQ' : A ⊆ Q' := coarsen_unique G τ (Nat.sub_le _ _) hA hQ' hu huQ'
      have hE : quotientEdge G τ A C := by
        refine ⟨?_, e.1, hu, hw⟩
        rintro rfl
        obtain ⟨x, hx⟩ := part_nonempty G τ hA
        exact Finset.disjoint_left.1 hdisj hx (hCQ hx)
      have hlt := mu_lt h hQ hQ' hA hC hAQ' hCQ hdisj hE
      have h1 := ih _ (by omega) Q' hQ' le_rfl
      have h2 := reach_part h c.rounds le_rfl Q' hQ' e.1 huQ'
      have h3 : (e.1, c.representative e.2) ∈ c.guide G τ :=
        (mem_guide G τ c _ _).2 (Or.inr (Or.inl ⟨e, he, rfl, rfl⟩))
      exact (h1.trans h2).tail h3

lemma reach_all {c : Construction} (h : PreOK G τ c) {v : ℕ} (hv : v ∈ G.vertices) :
    Relation.ReflTransGen (fun x y => (x, y) ∈ c.guide G τ) (dummy G) v := by
  obtain ⟨Q, hQ, hvQ⟩ := partition_exists (partition_Ps G τ c.rounds) hv
  exact (reach_final h _ Q hQ le_rfl).trans (reach_part h c.rounds le_rfl Q hQ v hvQ)

end Guide

section Generic

lemma mem_guideChildren {E : List (ℕ × ℕ)} {v u : ℕ} :
    u ∈ guideChildren E v ↔ (v, u) ∈ E := by
  unfold guideChildren
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨he, rfl⟩, rfl⟩; exact he
  · intro h; exact ⟨(v, u), ⟨h, rfl⟩, rfl⟩

def reachN (E : List (ℕ × ℕ)) (ρ : ℕ) : ℕ → ℕ → Prop
  | 0, x => x = ρ
  | k + 1, x => ∃ w, reachN E ρ k w ∧ (w, x) ∈ E

lemma rtg_reachN {E : List (ℕ × ℕ)} {ρ x : ℕ}
    (h : Relation.ReflTransGen (fun a b => (a, b) ∈ E) ρ x) : ∃ k, reachN E ρ k x := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hab ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, _, hk, hab⟩

lemma wf_children (E : List (ℕ × ℕ)) (ρ : ℕ)
    (huniq : ∀ w w' u, (w, u) ∈ E → (w', u) ∈ E → w = w')
    (hroot : ∀ w, (w, ρ) ∉ E)
    (hreach : ∀ v u, (v, u) ∈ E → Relation.ReflTransGen (fun a b => (a, b) ∈ E) ρ v) :
    WellFounded (fun u v => u ∈ guideChildren E v) := by
  classical
  let D : ℕ → ℕ := fun x => if h : ∃ k, reachN E ρ k x then Nat.find h else 0
  have key : ∀ v u, (v, u) ∈ E → D v < D u := by
    intro v u he
    have hv := rtg_reachN (hreach v u he)
    have hu : ∃ k, reachN E ρ k u := ⟨Nat.find hv + 1, v, Nat.find_spec hv, he⟩
    simp only [D, dif_pos hv, dif_pos hu]
    rcases hk : Nat.find hu with _ | k
    · have := Nat.find_spec hu
      rw [hk] at this
      exact absurd (this ▸ he) (hroot v)
    · have := Nat.find_spec hu
      rw [hk] at this
      obtain ⟨w, hw, hwu⟩ := this
      rw [huniq w v u hwu he] at hw
      have := Nat.find_min' hv hw
      omega
  let Bd := (E.map (fun e => D e.2)).sum
  have hbd : ∀ v u, (v, u) ∈ E → D u ≤ Bd := by
    intro v u he
    exact List.le_sum_of_mem (List.mem_map.2 ⟨(v, u), he, rfl⟩)
  refine Subrelation.wf ?_ (InvImage.wf (fun x => Bd - D x) Nat.lt_wfRel.wf)
  intro u v huv
  rw [mem_guideChildren] at huv
  have h1 := key v u huv
  have h2 := hbd v u huv
  show Bd - D u < Bd - D v
  omega

lemma exists_ret (E : List (ℕ × ℕ)) (bb : ℕ → ℕ) (t : ℕ)
    (hwf : WellFounded (fun u v => u ∈ guideChildren E v)) :
    ∃ ret : ℕ → ℕ, ∀ v, ret v =
      if t < bb v + ∑ u ∈ guideChildren E v, ret u then 0
      else bb v + ∑ u ∈ guideChildren E v, ret u := by
  let F : ∀ v, (∀ u, u ∈ guideChildren E v → ℕ) → ℕ := fun v rec =>
    let s := bb v + ∑ u ∈ (guideChildren E v).attach, rec u.1 u.2
    if t < s then 0 else s
  refine ⟨hwf.fix F, fun v => ?_⟩
  rw [hwf.fix_eq]
  simp only [F]
  rw [Finset.sum_attach (guideChildren E v) (fun u => hwf.fix F u)]

lemma exists_sorted (G : Network) (C : Finset ℕ) : ∃ xs, SortedTails G C xs := by
  let le : ℕ → ℕ → Bool := fun u v => decide (weight G {v} C ≤ weight G {u} C)
  let xs := (positiveExternalTails G C).toList.mergeSort le
  have hperm : xs.Perm (positiveExternalTails G C).toList := List.mergeSort_perm _ _
  refine ⟨xs, hperm.nodup_iff.2 (Finset.nodup_toList _), ?_, ?_⟩
  · ext x; rw [List.mem_toFinset, hperm.mem_iff, Finset.mem_toList]
  · have := List.pairwise_mergeSort (le := le)
      (fun a b c hab hbc => by
        simp only [le, decide_eq_true_eq] at hab hbc ⊢; linarith)
      (fun a b => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      (positiveExternalTails G C).toList
    exact this.imp (fun hab => by simpa [le] using hab)

lemma exists_greedy (V : Finset ℕ) :
    ∀ n, ∀ groups : List (Finset ℕ), groups.length ≤ n →
      (∀ g ∈ groups, g.Nonempty ∧ g ⊆ V) → ∃ l, Greedy V groups l := by
  intro n
  induction n with
  | zero =>
    intro groups hlen _
    have : groups = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨[], this⟩
  | succ n ih =>
    intro groups hlen hg
    rcases groups with _ | ⟨g0, rest⟩
    · exact ⟨[], rfl⟩
    obtain ⟨x, hx⟩ := (hg g0 (by simp)).1
    have hxV : x ∈ V := (hg g0 (by simp)).2 hx
    obtain ⟨v, hvV, hvmax⟩ := Finset.exists_max_image V (uncoveredCount (g0 :: rest)) ⟨x, hxV⟩
    have hpos : 0 < uncoveredCount (g0 :: rest) v := by
      have h1 := hvmax x hxV
      have h2 : 0 < uncoveredCount (g0 :: rest) x := by
        unfold uncoveredCount
        apply List.length_pos_of_mem (a := g0)
        simp [hx]
      omega
    have hlt : ((g0 :: rest).filter fun g => v ∉ g).length < (g0 :: rest).length := by
      unfold uncoveredCount at hpos
      obtain ⟨g, hg1⟩ := List.length_pos_iff_exists_mem.1 hpos
      rw [List.mem_filter] at hg1
      apply List.length_filter_lt_length_iff_exists.2
      exact ⟨g, hg1.1, by simpa using hg1.2⟩
    obtain ⟨l, hl⟩ := ih ((g0 :: rest).filter fun g => v ∉ g) (by omega)
      (fun g hgm => hg g (List.mem_of_mem_filter hgm))
    exact ⟨v :: l, hvV, hpos, hvmax, hl⟩

lemma fullGroups_spec {d : ℕ} (hd : 1 ≤ d) {xs : List ℕ} {g : Finset ℕ}
    (hg : g ∈ fullGroups d xs) : g.Nonempty ∧ ∀ x ∈ g, x ∈ xs := by
  unfold fullGroups at hg
  rw [List.mem_map] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  rw [List.mem_range] at hi
  constructor
  · have h1 : (i + 1) * d ≤ xs.length := by
      calc (i + 1) * d ≤ xs.length / d * d := Nat.mul_le_mul_right _ hi
        _ ≤ xs.length := Nat.div_mul_le_self _ _
    have hlen : 0 < ((xs.drop (i * d)).take d).length := by
      rw [List.length_take, List.length_drop]
      have : i * d + d ≤ xs.length := by rw [Nat.add_mul, one_mul] at h1; exact h1
      omega
    obtain ⟨y, hy⟩ := List.length_pos_iff_exists_mem.1 hlen
    exact ⟨y, List.mem_toFinset.2 hy⟩
  · intro x hx
    rw [List.mem_toFinset] at hx
    exact List.mem_of_mem_drop (List.mem_of_mem_take hx)

end Generic
end LCAux

theorem solution
    (G : Network) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ)
    (hG : Prepared G r) (hd : 1 ≤ d) (hdn : d ≤ G.vertices.card)
    (hL : 0 < L) (ht : 1 ≤ t) : ∃ c, LegalConstruction G r d L b t c := by
  classical
  set τ : ℝ := (L : ℝ) / (4 * d) with hτ
  have hstop := LCAux.exists_stop G τ (G.vertices.card / d)
  set R := Nat.find hstop with hR
  have hR1 : 1 ≤ R := (Nat.find_spec hstop).1
  set parents : Finset (Finset ℕ) := (Finset.range R).biUnion
    (fun i => (LCAux.Ps G τ (i + 1)).filter (fun C => C ∉ LCAux.Ps G τ i)) with hpar
  have mem_parents : ∀ C, C ∈ parents ↔
      ∃ i < R, C ∈ LCAux.Ps G τ (i + 1) ∧ C ∉ LCAux.Ps G τ i := by
    intro C
    rw [hpar, Finset.mem_biUnion]
    simp only [Finset.mem_range, Finset.mem_filter]
  have hjex : ∀ C, LCAux.genuine G τ C → ∃ edges : List (ℕ × Finset ℕ),
      LegalJoin G τ (LCAux.rep G τ)
        ⟨C, LCAux.childrenOf G τ C, LCAux.heavyOf G τ C, edges⟩ :=
    fun C hC => LCAux.join_exists G τ hC
  choose! je hje using hjex
  let mkJ : Finset ℕ → JoinGuide :=
    fun C => ⟨C, LCAux.childrenOf G τ C, LCAux.heavyOf G τ C, je C⟩
  have htails : ∀ C : Finset ℕ, ∃ xs, SortedTails G C xs := fun C => LCAux.exists_sorted G C
  choose tl htl using htails
  set old := LCAux.Ps G τ (R - 1) with hold
  set groups := (unchangedSources G r τ old).toList.flatMap
    (fun C => fullGroups d (tl C)) with hgroups
  have hgroupsOK : ∀ g ∈ groups, g.Nonempty ∧ g ⊆ G.vertices := by
    intro g hg
    rw [hgroups, List.mem_flatMap] at hg
    obtain ⟨C, -, hgC⟩ := hg
    obtain ⟨hne, hmem⟩ := LCAux.fullGroups_spec hd hgC
    refine ⟨hne, fun x hx => ?_⟩
    have hx' : x ∈ (tl C).toFinset := List.mem_toFinset.2 (hmem x hx)
    rw [(htl C).2.1] at hx'
    unfold positiveExternalTails at hx'
    rw [Finset.mem_filter, Finset.mem_sdiff] at hx'
    exact hx'.1.1
  obtain ⟨gl, hgl⟩ := LCAux.exists_greedy G.vertices groups.length groups le_rfl hgroupsOK
  let c0 : Construction :=
    ⟨R, LCAux.Ps G τ, LCAux.rep G τ, parents.toList.map mkJ, tl, gl, [], fun _ => 0⟩
  have hPR : LCAux.Ps G τ R = mergeRound G τ old := by
    rw [hold, ← LCAux.Ps_succ, Nat.sub_add_cancel hR1]
  have hfe : ∀ Q ∈ LCAux.Ps G τ R \ c0.finalSources G τ, ∃ u, ∃ A ∈ old, ∃ C ∈ old,
      u ∈ A ∧ Disjoint A Q ∧ C ⊆ Q ∧ τ < weight G {u} C := by
    intro Q hQ
    rw [Finset.mem_sdiff, LCAux.mem_finalSources] at hQ
    obtain ⟨hQR, hns⟩ := hQ
    have hns' : ¬ FinalSource G τ old Q := fun h' => hns ⟨hQR, h'⟩
    have hQm : Q ∈ mergeRound G τ old := hPR ▸ hQR
    unfold FinalSource at hns'
    push Not at hns'
    obtain ⟨A, hA, B, hB, hBQ, hE, hAQ⟩ := hns' hQm
    obtain ⟨u, hu, hw⟩ := hE.2
    refine ⟨u, A, hA, B, hB, hu, ?_, hBQ, hw⟩
    rw [LCAux.mergeRound_eq] at hQm
    obtain ⟨A1, hA1, rfl⟩ := Finset.mem_image.1 hQm
    rw [Finset.disjoint_left]
    intro x hxA hxQ
    have hpart := LCAux.partition_Ps G τ (R - 1)
    have := LCAux.scc_of_meet G τ hpart hA hxA hxQ
    exact hAQ ((LCAux.sub_Mg_iff G τ hpart hA).2 ((LCAux.mem_scc G τ).1 this).2)
  choose! fw hfw using hfe
  let c1 : Construction := { c0 with finalEdges :=
    (LCAux.Ps G τ R \ c0.finalSources G τ).toList.map (fun Q => (fw Q, Q)) }
  have hFS : c1.finalSources G τ = c0.finalSources G τ := rfl
  have hpre : LCAux.PreOK G τ c1 := by
    refine ⟨hR1, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      simp only [c1, c0, List.mem_map, Finset.mem_toList] at hj
      obtain ⟨C, hC, rfl⟩ := hj
      obtain ⟨i, hi, h1, h2⟩ := (mem_parents C).1 hC
      refine ⟨hje C ⟨i, h1, h2⟩, i, hi, h1, h2, ?_⟩
      ext B
      show B ∈ LCAux.childrenOf G τ C ↔ _
      rw [LCAux.mem_childrenOf, LCAux.gi_eq G τ h1 h2, Finset.mem_filter]
    · simp only [c1, c0, List.map_map]
      have : (JoinGuide.parent ∘ mkJ) = id := rfl
      rw [this, List.map_id]; exact Finset.nodup_toList _
    · intro i hi C hC hC'
      exact ⟨mkJ C, List.mem_map.2 ⟨C, Finset.mem_toList.2 ((mem_parents C).2
        ⟨i, hi, hC, hC'⟩), rfl⟩, rfl⟩
    · simp only [c1, List.map_map]
      have : (Prod.snd ∘ fun Q => (fw Q, Q)) = id := rfl
      rw [this, List.map_id]; exact Finset.nodup_toList _
    · simp only [c1, List.map_map]
      have : (Prod.snd ∘ fun Q => (fw Q, Q)) = id := rfl
      rw [this, List.map_id, Finset.toList_toFinset, hFS]
    · intro u Q huQ
      simp only [c1, List.mem_map, Finset.mem_toList, Prod.mk.injEq] at huQ
      obtain ⟨Q', hQ', rfl, rfl⟩ := huQ
      exact hfw Q' hQ'
  have hdummy : dummy G ∉ G.vertices := by
    intro h
    have h2 : dummy G ≤ G.vertices.sup id := Finset.le_sup (f := id) h
    unfold dummy at h2
    omega
  have hheadV : ∀ w u, (w, u) ∈ c1.guide G τ → u ∈ G.vertices := by
    intro w u h
    rw [LCAux.mem_guide] at h
    rcases h with ⟨j, hj, e, he, -, rfl⟩ | ⟨e, he, -, rfl⟩ | ⟨Q, hQ, -, rfl⟩
    · obtain ⟨hB, -⟩ := LCAux.join_target hpre hj he
      have hBP := ((LCAux.join_child hpre hj).1 hB).1
      exact LCAux.part_sub_V hBP (LCAux.rep_part_mem hpre hBP)
    · have hP := (LCAux.final_target hpre he).1
      exact LCAux.part_sub_V hP (LCAux.rep_part_mem hpre hP)
    · have hP := LCAux.source_part hpre hQ
      exact LCAux.part_sub_V hP (LCAux.rep_part_mem hpre hP)
  have htailV : ∀ w u, (w, u) ∈ c1.guide G τ → w = dummy G ∨ w ∈ G.vertices := by
    intro w u h
    rw [LCAux.mem_guide] at h
    rcases h with ⟨j, hj, e, he, rfl, -⟩ | ⟨e, he, rfl, -⟩ | ⟨Q, hQ, rfl, -⟩
    · right
      obtain ⟨hl, -⟩ := hpre.joins_legal j hj
      obtain ⟨A, hA, huA, -⟩ := hl.2.2.2.2.2.2.2.1 e.1 e.2 he
      have hAP := ((LCAux.join_child hpre hj).1 hA).1
      exact LCAux.part_sub_V hAP huA
    · right
      obtain ⟨A, hA, -, -, hu, -⟩ := hpre.fe_wit e.1 e.2 he
      exact LCAux.part_sub_V (i := R - 1) hA hu
    · left; rfl
  have hwf := LCAux.wf_children (c1.guide G τ) (dummy G) (LCAux.unique_parent hpre)
    (fun w h => hdummy (hheadV w _ h))
    (fun v u h => by
      rcases htailV v u h with rfl | hv
      · exact Relation.ReflTransGen.refl
      · exact LCAux.reach_all hpre hv)
  obtain ⟨ret, hret⟩ := LCAux.exists_ret (c1.guide G τ)
    (fun u => if u = dummy G then 0 else b u) t hwf
  refine ⟨{ c1 with retained := ret }, ?_⟩
  refine ⟨hR1, rfl, fun i _ => LCAux.partition_Ps G τ i, fun i _ => LCAux.Ps_succ G τ i,
    ?_, (Nat.find_spec hstop).2, ?_, hpre.joins_nodup, hpre.joins_legal, hpre.joins_all,
    fun C _ => htl C, hgl, hpre.fe_nodup, hpre.fe_eq, hpre.fe_wit, ?_⟩
  · intro i hi1 hi2
    by_contra hcon
    push Not at hcon
    have := Nat.find_min' hstop ⟨hi1, hcon⟩
    have hi2' : i < R := hi2
    omega
  · intro i _ C hC
    exact LCAux.rep_mem' G τ (LCAux.part_nonempty G τ hC)
  · intro v _
    exact hret v
