-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.postorder_charging
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:23:13.44253+00:00
-- url     : https://prove2.me/submissions/2a00bc57-8b96-4431-a259-82851efde1ef

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact
open Finset

namespace POAux

theorem mem_guideChildren (E : List (ℕ × ℕ)) (w u : ℕ) :
    u ∈ guideChildren E w ↔ (w, u) ∈ E := by
  unfold guideChildren
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, h3⟩
    simp only at h2 h3
    subst h2; subst h3; exact h1
  · intro h; exact ⟨(w, u), ⟨h, rfl⟩, rfl⟩

theorem sum_biUnion_le' (s : Finset ℕ) (f : ℕ → Finset ℕ) (R : ℕ → ℕ) :
    ∑ u ∈ s.biUnion f, R u ≤ ∑ w ∈ s, ∑ u ∈ f w, R u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := R)
    omega

theorem clauseA (E : List (ℕ × ℕ)) (R b' : ℕ → ℕ) (t : ℕ) (X : Finset ℕ)
    (hR : ∀ v ∈ X, R v = b' v + ∑ u ∈ guideChildren E v, R u)
    (ht : ∀ v ∈ X, R v ≤ t)
    (hin : ∀ u ∈ X, ∃ w, (w, u) ∈ E) :
    ∑ v ∈ X, b' v ≤ t * guideEntries E X := by
  classical
  set T := X.filter (fun u => ¬ ∃ w ∈ X, u ∈ guideChildren E w) with hT
  have h1 : ∑ v ∈ X, R v = ∑ v ∈ X, b' v + ∑ v ∈ X, ∑ u ∈ guideChildren E v, R u := by
    rw [← sum_add_distrib]; exact sum_congr rfl hR
  have h2 : ∑ u ∈ X.filter (fun u => ∃ w ∈ X, u ∈ guideChildren E w), R u ≤
      ∑ w ∈ X, ∑ u ∈ guideChildren E w, R u := by
    refine le_trans (sum_le_sum_of_subset ?_) (sum_biUnion_le' X _ R)
    intro u hu
    simp only [mem_filter] at hu
    obtain ⟨_, w, hw, hu⟩ := hu
    exact mem_biUnion.2 ⟨w, hw, hu⟩
  have h3 : ∑ u ∈ X.filter (fun u => ∃ w ∈ X, u ∈ guideChildren E w), R u + ∑ u ∈ T, R u =
      ∑ u ∈ X, R u := sum_filter_add_sum_filter_not X _ R
  have h4 : ∑ u ∈ T, R u ≤ T.card * t := by
    have := sum_le_card_nsmul T R t (fun x hx => ht x (mem_filter.1 hx).1)
    simpa using this
  have h5 : T.card ≤ guideEntries E X := by
    unfold guideEntries
    have hF : T ⊆ ((E.filter fun e => e.1 ∉ X ∧ e.2 ∈ X).map Prod.snd).toFinset := by
      intro u hu
      rw [hT, mem_filter] at hu
      obtain ⟨huX, hno⟩ := hu
      obtain ⟨w, hw⟩ := hin u huX
      have hwX : w ∉ X := fun hwX => hno ⟨w, hwX, (mem_guideChildren E w u).2 hw⟩
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨(w, u), ⟨hw, hwX, huX⟩, rfl⟩
    refine le_trans (card_le_card hF) ((List.toFinset_card_le _).trans (List.length_map _).le)
  have h6 : T.card * t ≤ guideEntries E X * t := Nat.mul_le_mul_right _ h5
  rw [Nat.mul_comm t]
  omega

theorem clauseB (E : List (ℕ × ℕ)) (R b' : ℕ → ℕ) (t : ℕ) (V' : Finset ℕ)
    (hR : ∀ v ∈ V', R v = if t < b' v + ∑ u ∈ guideChildren E v, R u then 0
      else b' v + ∑ u ∈ guideChildren E v, R u)
    (hhead : ∀ e ∈ E, e.2 ∈ V')
    (huniq : ∀ w1 w2 u, (w1, u) ∈ E → (w2, u) ∈ E → w1 = w2) :
    (V'.filter (fun v => t < b' v + ∑ u ∈ guideChildren E v, R u)).card * (t + 1) ≤
      ∑ v ∈ V', b' v := by
  classical
  set s : ℕ → ℕ := fun v => b' v + ∑ u ∈ guideChildren E v, R u with hs
  set M := V'.filter (fun v => t < s v) with hM
  have hdisj : (V' : Set ℕ).PairwiseDisjoint (guideChildren E) := by
    intro w1 _ w2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact hne (huniq w1 w2 u ((mem_guideChildren E _ _).1 h1) ((mem_guideChildren E _ _).1 h2))
  have hsub : V'.biUnion (guideChildren E) ⊆ V' := by
    intro u hu
    obtain ⟨w, _, hu⟩ := mem_biUnion.1 hu
    exact hhead (w, u) ((mem_guideChildren E _ _).1 hu)
  have h1 : ∑ w ∈ V', ∑ u ∈ guideChildren E w, R u ≤ ∑ u ∈ V', R u := by
    rw [← sum_biUnion hdisj]
    exact sum_le_sum_of_subset hsub
  have h2 : ∑ u ∈ V', R u = ∑ u ∈ V'.filter (fun v => ¬ t < s v), s u := by
    rw [← sum_filter_add_sum_filter_not V' (fun v => t < s v) R]
    have hA : ∑ u ∈ V'.filter (fun v => t < s v), R u = 0 := by
      apply sum_eq_zero; intro u hu
      rw [mem_filter] at hu
      rw [hR u hu.1]; simp only [hs] at hu; simp [hu.2]
    rw [hA, zero_add]
    apply sum_congr rfl; intro u hu
    rw [mem_filter] at hu
    rw [hR u hu.1]; simp only [hs] at hu; simp [hu.2, hs]
  have h3 : ∑ v ∈ V', s v = ∑ v ∈ V', b' v + ∑ w ∈ V', ∑ u ∈ guideChildren E w, R u := by
    simp only [hs]; rw [sum_add_distrib]
  have h4 : ∑ v ∈ M, s v + ∑ u ∈ V'.filter (fun v => ¬ t < s v), s u = ∑ v ∈ V', s v :=
    sum_filter_add_sum_filter_not V' _ s
  have h5 : M.card * (t + 1) ≤ ∑ v ∈ M, s v := by
    have := card_nsmul_le_sum M s (t + 1) (fun x hx => (mem_filter.1 hx).2)
    simpa using this
  omega

end POAux



namespace POAux

theorem part_eq {V : Finset ℕ} {P : Parts} (hP : ChenCapacityTerminals.Exact.Partition V P)
    {A B : Finset ℕ} (hA : A ∈ P) (hB : B ∈ P) {x : ℕ} (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra h
  exact Finset.disjoint_left.1 (hP.2.2 A hA B hB h) hxA hxB

theorem exists_part {V : Finset ℕ} {P : Parts} (hP : ChenCapacityTerminals.Exact.Partition V P)
    {x : ℕ} (hx : x ∈ V) : ∃ A ∈ P, x ∈ A := by
  rw [← hP.2.1] at hx
  obtain ⟨A, hA, hxA⟩ := mem_biUnion.1 hx
  exact ⟨A, hA, hxA⟩

theorem coarsen1 (G : Network) (τ : ℝ) (P : Parts) {A : Finset ℕ} (hA : A ∈ P) :
    ∃ B ∈ mergeRound G τ P, A ⊆ B := by
  classical
  refine ⟨(sccParts G τ P A).biUnion id, ?_, ?_⟩
  · unfold mergeRound; exact mem_image_of_mem _ hA
  · intro x hx
    refine mem_biUnion.2 ⟨A, ?_, hx⟩
    unfold sccParts
    simp only [mem_filter]
    exact ⟨hA, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

section
variable (G : Network) (τ : ℝ) (c : Construction)
  (hpart : ∀ i ≤ c.rounds, ChenCapacityTerminals.Exact.Partition G.vertices (c.partitions i))
  (hmerge : ∀ i < c.rounds, c.partitions (i + 1) = mergeRound G τ (c.partitions i))
  (hrep : ∀ i ≤ c.rounds, ∀ C ∈ c.partitions i, c.representative C ∈ C)
  (hjoin : ∀ j ∈ c.joins, LegalJoin G τ c.representative j ∧
      ∃ i < c.rounds, j.parent ∈ c.partitions (i + 1) ∧ j.parent ∉ c.partitions i ∧
        j.children = (c.partitions i).filter (fun C => C ⊆ j.parent))
  (hjex : ∀ i < c.rounds, ∀ C ∈ c.partitions (i + 1), C ∉ c.partitions i →
      ∃ j ∈ c.joins, j.parent = C)

include hmerge in
theorem coarsen {i k : ℕ} (hik : i ≤ k) (hk : k ≤ c.rounds) {A : Finset ℕ}
    (hA : A ∈ c.partitions i) : ∃ B ∈ c.partitions k, A ⊆ B := by
  induction k, hik using Nat.le_induction with
  | base => exact ⟨A, hA, subset_refl _⟩
  | succ k hik ih =>
    obtain ⟨B, hB, hAB⟩ := ih (by omega)
    obtain ⟨D, hD, hBD⟩ := coarsen1 G τ _ hB
    rw [← hmerge k (by omega)] at hD
    exact ⟨D, hD, hAB.trans hBD⟩

include hpart hmerge in
theorem persist {a b e : ℕ} (hab : a ≤ b) (hbe : b ≤ e) (he : e ≤ c.rounds) {A : Finset ℕ}
    (ha : A ∈ c.partitions a) (he' : A ∈ c.partitions e) : A ∈ c.partitions b := by
  obtain ⟨x, hx⟩ := ((hpart a (by omega)).1 A ha).1
  obtain ⟨B, hB, hAB⟩ := coarsen G τ c hmerge hab (by omega) ha
  obtain ⟨D, hD, hBD⟩ := coarsen G τ c hmerge hbe he hB
  have h1 : A = D := part_eq (hpart e he) he' hD hx (hBD (hAB hx))
  have h2 : B = A := subset_antisymm (h1 ▸ hBD) hAB
  rwa [h2] at hB

include hpart hmerge in
theorem round_unique {D : Finset ℕ} {i k : ℕ} (hi : i < c.rounds) (hk : k < c.rounds)
    (hi1 : D ∈ c.partitions (i + 1)) (hi0 : D ∉ c.partitions i)
    (hk1 : D ∈ c.partitions (k + 1)) (hk0 : D ∉ c.partitions k) : i = k := by
  rcases lt_trichotomy i k with h | h | h
  · exact absurd (persist G τ c hpart hmerge (a := i + 1) (b := k) (e := k + 1)
      (by omega) (by omega) (by omega) hi1 hk1) hk0
  · exact h
  · exact absurd (persist G τ c hpart hmerge (a := k + 1) (b := i) (e := i + 1)
      (by omega) (by omega) (by omega) hk1 hi1) hi0

include hpart hmerge hrep hjoin hjex in
/-- Going up from a nonheavy child, the representative never returns. -/
theorem rep_chain {j : JoinGuide} (hj : j ∈ c.joins) {i : ℕ} (hi : i < c.rounds)
    (hpi1 : j.parent ∈ c.partitions (i + 1))
    (hch : j.children = (c.partitions i).filter (fun C => C ⊆ j.parent))
    {C : Finset ℕ} (hC : C ∈ j.children) (hCh : C ≠ j.heavy) :
    ∀ k, i < k → k ≤ c.rounds → ∀ D ∈ c.partitions k,
      c.representative C ∈ D → c.representative D ≠ c.representative C := by
  have hLJ := (hjoin j hj).1
  obtain ⟨_, _, hheavy, _, hrepj, _⟩ := hLJ
  intro k hik
  induction k, (show i + 1 ≤ k by omega) using Nat.le_induction with
  | base =>
    intro _ D hD huD
    have hC' := hC; rw [hch, mem_filter] at hC'
    have huC : c.representative C ∈ C := hrep i (by omega) C hC'.1
    have hDp : D = j.parent := part_eq (hpart (i + 1) (by omega)) hD hpi1 huD (hC'.2 huC)
    rw [hDp, hrepj]
    have hh := hheavy; rw [hch, mem_filter] at hh
    have hdisj := (hpart i (by omega)).2.2 C hC'.1 j.heavy hh.1 hCh
    intro heq
    have : c.representative j.heavy ∈ j.heavy := hrep i (by omega) _ hh.1
    rw [heq] at this
    exact Finset.disjoint_left.1 hdisj huC this
  | succ k hk ih =>
    intro hkN D hD huD
    by_cases hDk : D ∈ c.partitions k
    · exact ih (by omega) (by omega) D hDk huD
    obtain ⟨j', hj', hpar⟩ := hjex k (by omega) D hD hDk
    obtain ⟨⟨_, _, hheavy', _, hrepj', _⟩, i', hi', hp1', hp0', hch'⟩ := hjoin j' hj'
    rw [hpar] at hp1' hp0' hch' hrepj'
    have hik' : i' = k := round_unique G τ c hpart hmerge hi' (by omega) hp1' hp0' hD hDk
    subst hik'
    rw [hrepj']
    have hh := hheavy'; rw [hch', mem_filter] at hh
    by_cases huh : c.representative C ∈ j'.heavy
    · exact ih (by omega) (by omega) _ hh.1 huh
    · intro heq
      have : c.representative j'.heavy ∈ j'.heavy := hrep i' (by omega) _ hh.1
      rw [heq] at this
      exact huh this

end

theorem mem_guide_cases (G : Network) (τ : ℝ) (c : Construction) {w u : ℕ}
    (h : (w, u) ∈ c.guide G τ) :
    (∃ j ∈ c.joins, ∃ C, (w, C) ∈ j.edges ∧ u = c.representative C) ∨
    (∃ Q, (w, Q) ∈ c.finalEdges ∧ u = c.representative Q) ∨
    (w = dummy G ∧ ∃ Q ∈ c.finalSources G τ, u = c.representative Q) := by
  unfold Construction.guide at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Prod.mk.injEq] at h
  rcases h with (⟨j, hj, ⟨a, C⟩, he, h1, h2⟩ | ⟨⟨a, Q⟩, he, h1, h2⟩) | ⟨Q, hQ, h1, h2⟩
  · simp only at h1 h2; subst h1; exact Or.inl ⟨j, hj, C, he, h2.symm⟩
  · simp only at h1 h2; subst h1; exact Or.inr (Or.inl ⟨Q, he, h2.symm⟩)
  · exact Or.inr (Or.inr ⟨h1.symm, Q, hQ, h2.symm⟩)

theorem join_mem_guide (G : Network) (τ : ℝ) (c : Construction) {j : JoinGuide}
    (hj : j ∈ c.joins) {w : ℕ} {C : Finset ℕ} (he : (w, C) ∈ j.edges) :
    (w, c.representative C) ∈ c.guide G τ := by
  unfold Construction.guide
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Prod.mk.injEq]
  exact Or.inl (Or.inl ⟨j, hj, (w, C), he, rfl, rfl⟩)

theorem final_mem_guide (G : Network) (τ : ℝ) (c : Construction) {w : ℕ} {Q : Finset ℕ}
    (he : (w, Q) ∈ c.finalEdges) : (w, c.representative Q) ∈ c.guide G τ := by
  unfold Construction.guide
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Prod.mk.injEq]
  exact Or.inl (Or.inr ⟨(w, Q), he, rfl, rfl⟩)

theorem dummy_mem_guide (G : Network) (τ : ℝ) (c : Construction) {Q : Finset ℕ}
    (hQ : Q ∈ c.finalSources G τ) : (dummy G, c.representative Q) ∈ c.guide G τ := by
  unfold Construction.guide
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Prod.mk.injEq]
  exact Or.inr ⟨Q, hQ, by simp⟩

theorem finalSources_sub (G : Network) (τ : ℝ) (c : Construction) {Q : Finset ℕ}
    (hQ : Q ∈ c.finalSources G τ) : Q ∈ c.partitions c.rounds := by
  classical
  unfold Construction.finalSources at hQ
  exact (mem_filter.1 hQ).1

theorem final_edge_target (G : Network) (τ : ℝ) (c : Construction)
    (hfset : (c.finalEdges.map Prod.snd).toFinset = c.partitions c.rounds \ c.finalSources G τ)
    {w : ℕ} {Q : Finset ℕ} (he : (w, Q) ∈ c.finalEdges) :
    Q ∈ c.partitions c.rounds ∧ Q ∉ c.finalSources G τ := by
  have : Q ∈ (c.finalEdges.map Prod.snd).toFinset :=
    List.mem_toFinset.2 (List.mem_map.2 ⟨(w, Q), he, rfl⟩)
  rw [hfset, mem_sdiff] at this
  exact this

section
variable (G : Network) (τ : ℝ) (c : Construction)
  (hpart : ∀ i ≤ c.rounds, ChenCapacityTerminals.Exact.Partition G.vertices (c.partitions i))
  (hmerge : ∀ i < c.rounds, c.partitions (i + 1) = mergeRound G τ (c.partitions i))
  (hrep : ∀ i ≤ c.rounds, ∀ C ∈ c.partitions i, c.representative C ∈ C)
  (hjoin : ∀ j ∈ c.joins, LegalJoin G τ c.representative j ∧
      ∃ i < c.rounds, j.parent ∈ c.partitions (i + 1) ∧ j.parent ∉ c.partitions i ∧
        j.children = (c.partitions i).filter (fun C => C ⊆ j.parent))
  (hjex : ∀ i < c.rounds, ∀ C ∈ c.partitions (i + 1), C ∉ c.partitions i →
      ∃ j ∈ c.joins, j.parent = C)
  (hjnd : (c.joins.map JoinGuide.parent).Nodup)
  (hfnd : (c.finalEdges.map Prod.snd).Nodup)
  (hfset : (c.finalEdges.map Prod.snd).toFinset = c.partitions c.rounds \ c.finalSources G τ)

include hjoin in
theorem join_edge_data {j : JoinGuide} (hj : j ∈ c.joins) {w : ℕ} {C : Finset ℕ}
    (he : (w, C) ∈ j.edges) :
    ∃ i < c.rounds, j.parent ∈ c.partitions (i + 1) ∧
      j.children = (c.partitions i).filter (fun C => C ⊆ j.parent) ∧
      C ∈ j.children ∧ C ≠ j.heavy ∧ C ∈ c.partitions i ∧ C ⊆ j.parent := by
  obtain ⟨⟨_, _, _, _, _, _, hset, _⟩, i, hi, hp1, _, hch⟩ := hjoin j hj
  have hC : C ∈ (j.edges.map Prod.snd).toFinset :=
    List.mem_toFinset.2 (List.mem_map.2 ⟨(w, C), he, rfl⟩)
  rw [hset, mem_sdiff, Finset.mem_singleton] at hC
  have hC2 := hC.1
  rw [hch, mem_filter] at hC2
  exact ⟨i, hi, hp1, hch, hC.1, hC.2, hC2.1, hC2.2⟩

include hpart hmerge hrep hjoin hjex in
theorem join_vs_final {j : JoinGuide} (hj : j ∈ c.joins) {w : ℕ} {C : Finset ℕ}
    (he : (w, C) ∈ j.edges) {Q : Finset ℕ} (hQ : Q ∈ c.partitions c.rounds)
    (heq : c.representative Q = c.representative C) : False := by
  obtain ⟨i, hi, hp1, hch, hC, hCh, _, _⟩ := join_edge_data G τ c hjoin hj he
  have hmem : c.representative C ∈ Q := heq ▸ hrep c.rounds le_rfl Q hQ
  exact rep_chain G τ c hpart hmerge hrep hjoin hjex hj hi hp1 hch hC hCh c.rounds hi le_rfl
    Q hQ hmem heq

include hpart hmerge hrep hjoin hjex hjnd in
theorem join_vs_join {j1 j2 : JoinGuide} (hj1 : j1 ∈ c.joins) (hj2 : j2 ∈ c.joins)
    {w1 w2 : ℕ} {C1 C2 : Finset ℕ} (he1 : (w1, C1) ∈ j1.edges) (he2 : (w2, C2) ∈ j2.edges)
    (heq : c.representative C1 = c.representative C2) : w1 = w2 := by
  obtain ⟨i1, hi1, hp1, hch1, hC1, hCh1, hC1P, hC1s⟩ := join_edge_data G τ c hjoin hj1 he1
  obtain ⟨i2, hi2, hp2, hch2, hC2, hCh2, hC2P, hC2s⟩ := join_edge_data G τ c hjoin hj2 he2
  have hu1 : c.representative C1 ∈ C1 := hrep i1 (by omega) C1 hC1P
  have hu2 : c.representative C1 ∈ C2 := heq ▸ hrep i2 (by omega) C2 hC2P
  rcases lt_trichotomy i1 i2 with h | h | h
  · exact absurd heq.symm (rep_chain G τ c hpart hmerge hrep hjoin hjex hj1 hi1 hp1 hch1 hC1
      hCh1 i2 h (by omega) C2 hC2P hu2)
  · subst h
    have hCC : C1 = C2 := part_eq (hpart i1 (by omega)) hC1P hC2P hu1 hu2
    subst hCC
    have hpp : j1.parent = j2.parent :=
      part_eq (hpart (i1 + 1) (by omega)) hp1 hp2 (hC1s hu1) (hC2s hu1)
    have hjj : j1 = j2 := List.inj_on_of_nodup_map hjnd hj1 hj2 hpp
    subst hjj
    obtain ⟨⟨_, _, _, _, _, hnd, _⟩, _⟩ := hjoin j1 hj1
    have := List.inj_on_of_nodup_map hnd he1 he2 rfl
    simp only [Prod.mk.injEq] at this
    exact this.1
  · exact absurd heq (rep_chain G τ c hpart hmerge hrep hjoin hjex hj2 hi2 hp2 hch2 hC2
      hCh2 i1 h (by omega) C1 hC1P (heq ▸ hu1))

include hpart hmerge hrep hjoin hjex hjnd hfnd hfset in
theorem guide_unique {w1 w2 u : ℕ} (h1 : (w1, u) ∈ c.guide G τ) (h2 : (w2, u) ∈ c.guide G τ) :
    w1 = w2 := by
  have hN := hrep c.rounds le_rfl
  rcases mem_guide_cases G τ c h1 with ⟨j1, hj1, C1, he1, hu1⟩ | ⟨Q1, he1, hu1⟩ | ⟨hw1, Q1, hQ1, hu1⟩ <;>
  rcases mem_guide_cases G τ c h2 with ⟨j2, hj2, C2, he2, hu2⟩ | ⟨Q2, he2, hu2⟩ | ⟨hw2, Q2, hQ2, hu2⟩
  · exact join_vs_join G τ c hpart hmerge hrep hjoin hjex hjnd hj1 hj2 he1 he2 (hu1 ▸ hu2)
  · exact (join_vs_final G τ c hpart hmerge hrep hjoin hjex hj1 he1
      (final_edge_target G τ c hfset he2).1 (hu2 ▸ hu1)).elim
  · exact (join_vs_final G τ c hpart hmerge hrep hjoin hjex hj1 he1
      (finalSources_sub G τ c hQ2) (hu2 ▸ hu1)).elim
  · exact (join_vs_final G τ c hpart hmerge hrep hjoin hjex hj2 he2
      (final_edge_target G τ c hfset he1).1 (hu1 ▸ hu2)).elim
  · have hQ1P := (final_edge_target G τ c hfset he1).1
    have hQ2P := (final_edge_target G τ c hfset he2).1
    have hQQ : Q1 = Q2 := part_eq (hpart c.rounds le_rfl) hQ1P hQ2P (hN Q1 hQ1P)
      (by rw [← hu1, hu2]; exact hN Q2 hQ2P)
    subst hQQ
    have := List.inj_on_of_nodup_map hfnd he1 he2 rfl
    simp only [Prod.mk.injEq] at this
    exact this.1
  · have hQ1P := final_edge_target G τ c hfset he1
    have hQ2P := finalSources_sub G τ c hQ2
    have hQQ : Q1 = Q2 := part_eq (hpart c.rounds le_rfl) hQ1P.1 hQ2P (hN Q1 hQ1P.1)
      (by rw [← hu1, hu2]; exact hN Q2 hQ2P)
    exact (hQ1P.2 (hQQ ▸ hQ2)).elim
  · exact (join_vs_final G τ c hpart hmerge hrep hjoin hjex hj2 he2
      (finalSources_sub G τ c hQ1) (hu1 ▸ hu2)).elim
  · have hQ2P := final_edge_target G τ c hfset he2
    have hQ1P := finalSources_sub G τ c hQ1
    have hQQ : Q2 = Q1 := part_eq (hpart c.rounds le_rfl) hQ2P.1 hQ1P (hN Q2 hQ2P.1)
      (by rw [← hu2, hu1]; exact hN Q1 hQ1P)
    exact (hQ2P.2 (hQQ ▸ hQ1)).elim
  · rw [hw1, hw2]

include hpart hrep hjoin hfset in
theorem guide_head {w u : ℕ} (h : (w, u) ∈ c.guide G τ) : u ∈ G.vertices := by
  rcases mem_guide_cases G τ c h with ⟨j, hj, C, he, hu⟩ | ⟨Q, he, hu⟩ | ⟨_, Q, hQ, hu⟩
  · obtain ⟨i, hi, _, _, _, _, hCP, _⟩ := join_edge_data G τ c hjoin hj he
    rw [hu]; exact (hpart i (by omega)).1 C hCP |>.2 (hrep i (by omega) C hCP)
  · have hQP := (final_edge_target G τ c hfset he).1
    rw [hu]; exact (hpart c.rounds le_rfl).1 Q hQP |>.2 (hrep c.rounds le_rfl Q hQP)
  · have hQP := finalSources_sub G τ c hQ
    rw [hu]; exact (hpart c.rounds le_rfl).1 Q hQP |>.2 (hrep c.rounds le_rfl Q hQP)

include hpart hmerge hrep hjoin hjex hfset in
theorem guide_in (h0 : c.partitions 0 = G.vertices.image (fun v => {v})) {v : ℕ}
    (hv : v ∈ G.vertices) : ∃ w, (w, v) ∈ c.guide G τ := by
  classical
  set S := (range (c.rounds + 1)).filter
    (fun i => ∃ D ∈ c.partitions i, v ∈ D ∧ c.representative D = v) with hS
  have hv0 : ({v} : Finset ℕ) ∈ c.partitions 0 := by rw [h0]; exact mem_image_of_mem _ hv
  have h0S : 0 ∈ S := by
    rw [hS, mem_filter]
    refine ⟨mem_range.2 (by omega), {v}, hv0, mem_singleton_self v, ?_⟩
    exact mem_singleton.1 (hrep 0 (Nat.zero_le _) {v} hv0)
  set m := S.max' ⟨0, h0S⟩ with hm
  have hmS : m ∈ S := max'_mem _ _
  have hle : ∀ i ∈ S, i ≤ m := fun i hi => le_max' S i hi
  rw [hS, mem_filter, mem_range] at hmS
  obtain ⟨hmN, D, hD, hvD, hrD⟩ := hmS
  rcases Nat.lt_or_ge m c.rounds with hlt | hge
  · obtain ⟨D', hD', hDD'⟩ := coarsen1 G τ _ hD
    rw [← hmerge m hlt] at hD'
    have hne : c.representative D' ≠ v := by
      intro heq
      have : m + 1 ∈ S := by
        rw [hS, mem_filter, mem_range]; exact ⟨by omega, D', hD', hDD' hvD, heq⟩
      have := hle _ this
      omega
    have hD'm : D' ∉ c.partitions m := by
      intro h
      apply hne
      rw [← part_eq (hpart m (by omega)) hD h hvD (hDD' hvD)]
      exact hrD
    obtain ⟨j, hj, hpar⟩ := hjex m hlt D' hD' hD'm
    obtain ⟨⟨_, _, _, _, hrepj, _, hset, _⟩, i', hi', hp1', hp0', hch'⟩ := hjoin j hj
    rw [hpar] at hp1' hp0' hch' hrepj
    have hii : i' = m := round_unique G τ c hpart hmerge hi' hlt hp1' hp0' hD' hD'm
    subst hii
    have hDch : D ∈ j.children := by rw [hch', mem_filter]; exact ⟨hD, hDD'⟩
    have hDh : D ≠ j.heavy := by
      intro h; apply hne; rw [hrepj, ← h, hrD]
    have : D ∈ (j.edges.map Prod.snd).toFinset := by
      rw [hset, mem_sdiff, mem_singleton]; exact ⟨hDch, hDh⟩
    obtain ⟨⟨w, D0⟩, he, hD0⟩ := List.mem_map.1 (List.mem_toFinset.1 this)
    simp only at hD0
    subst hD0
    refine ⟨w, ?_⟩
    rw [← hrD]; exact join_mem_guide G τ c hj he
  · have hmN' : m = c.rounds := by omega
    rw [hmN'] at hD
    by_cases hfs : D ∈ c.finalSources G τ
    · refine ⟨dummy G, ?_⟩
      rw [← hrD]; exact dummy_mem_guide G τ c hfs
    · have : D ∈ (c.finalEdges.map Prod.snd).toFinset := by
        rw [hfset, mem_sdiff]; exact ⟨hD, hfs⟩
      obtain ⟨⟨w, D0⟩, he, hD0⟩ := List.mem_map.1 (List.mem_toFinset.1 this)
      simp only at hD0
      subst hD0
      refine ⟨w, ?_⟩
      rw [← hrD]; exact final_mem_guide G τ c he

end

end POAux

namespace POAux

theorem greedy_sub {V : Finset ℕ} :
    ∀ (l : List ℕ) (groups : List (Finset ℕ)), Greedy V groups l → ∀ x ∈ l, x ∈ V
  | [], _, _, x, hx => by simp at hx
  | v :: rest, groups, h, x, hx => by
    simp only [Greedy] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact greedy_sub rest _ h.2.2.2 x hx

theorem dummy_not_mem (G : Network) : dummy G ∉ G.vertices := by
  intro h
  have h2 : id (dummy G) ≤ G.vertices.sup id := Finset.le_sup (f := id) h
  unfold dummy at h2
  simp only [id] at h2
  omega

end POAux

open POAux in
theorem solution
    (G : Network) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) (c : Construction)
    (hc : LegalConstruction G r d L b t c) :
    c.terminals G r ((L : ℝ) / (4 * d)) b t ⊆ G.vertices \ {r} ∧
    ((c.marks G ((L : ℝ) / (4 * d)) b t \ {r, dummy G}).card : ℝ) ≤
      (mass b G.vertices : ℝ) / (t + 1 : ℕ) ∧
    ∀ X ⊆ G.vertices \ (c.marks G ((L : ℝ) / (4 * d)) b t ∪ {r}),
      (mass b X : ℝ) ≤ (t : ℝ) * (guideEntries (c.guide G ((L : ℝ) / (4 * d))) X : ℝ) := by
  classical
  obtain ⟨h1, h0, hpart, hmerge, _, _, hrep, hjnd, hjoin, hjex, _, hgreedy, hfnd, hfset, _,
    hret⟩ := hc
  set τ : ℝ := (L : ℝ) / (4 * d) with hτ
  set b' : ℕ → ℕ := fun u => if u = dummy G then 0 else b u with hb'
  have hdum := dummy_not_mem G
  have hret' : ∀ v ∈ insert (dummy G) G.vertices, c.retained v =
      if t < b' v + ∑ u ∈ guideChildren (c.guide G τ) v, c.retained u then 0
      else b' v + ∑ u ∈ guideChildren (c.guide G τ) v, c.retained u := fun v hv => hret v hv
  have hmarks : ∀ v, v ∈ c.marks G τ b t ↔ v ∈ insert (dummy G) G.vertices ∧
      t < b' v + ∑ u ∈ guideChildren (c.guide G τ) v, c.retained u := by
    intro v; unfold Construction.marks; rw [mem_filter]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold Construction.terminals Construction.earlyProbes at hx
    rw [mem_union, mem_union] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨C, hC, rfl⟩ := mem_image.1 hx
      rw [mem_filter] at hC
      have hCN : C ∈ c.partitions c.rounds := by
        have h2 := hC.1
        unfold newSources at h2
        rw [mem_filter] at h2
        have e := hmerge (c.rounds - 1) (by omega)
        rw [Nat.sub_add_cancel h1] at e
        rw [e]; exact h2.1
      have hrC := hrep _ le_rfl C hCN
      refine mem_sdiff.2 ⟨((hpart _ le_rfl).1 C hCN).2 hrC, fun h => hC.2 ?_⟩
      rw [mem_singleton] at h; rw [← h]; exact hrC
    · rw [mem_sdiff, List.mem_toFinset] at hx
      exact mem_sdiff.2 ⟨greedy_sub _ _ hgreedy _ hx.1, hx.2⟩
    · rw [mem_sdiff, hmarks, mem_insert] at hx
      obtain ⟨⟨hx1 | hx1, _⟩, hx2⟩ := hx
      · exact (hx2 (by simp [hx1])).elim
      · refine mem_sdiff.2 ⟨hx1, fun h => hx2 ?_⟩
        rw [mem_singleton] at h; simp [h]
  · have hB := clauseB (c.guide G τ) c.retained b' t (insert (dummy G) G.vertices) hret'
      (fun e he => mem_insert_of_mem (guide_head G τ c hpart hrep hjoin hfset
        (show (e.1, e.2) ∈ c.guide G τ from he)))
      (fun w1 w2 u h1 h2 => guide_unique G τ c hpart hmerge hrep hjoin hjex hjnd hfnd hfset h1 h2)
    have hsum : ∑ v ∈ insert (dummy G) G.vertices, b' v = mass b G.vertices := by
      rw [sum_insert hdum]
      simp only [hb', if_pos rfl, zero_add]
      unfold mass
      apply sum_congr rfl
      intro v hv
      rw [if_neg (fun (h : v = dummy G) => hdum (h ▸ hv))]
    have hfilt : (insert (dummy G) G.vertices).filter
        (fun v => t < b' v + ∑ u ∈ guideChildren (c.guide G τ) v, c.retained u) =
        c.marks G τ b t := by
      ext v; rw [mem_filter, hmarks]
    rw [hfilt, hsum] at hB
    have hcard : (c.marks G τ b t \ {r, dummy G}).card ≤ (c.marks G τ b t).card :=
      card_le_card sdiff_subset
    rw [le_div_iff₀ (by positivity)]
    have : (c.marks G τ b t \ {r, dummy G}).card * (t + 1) ≤ mass b G.vertices :=
      le_trans (Nat.mul_le_mul_right _ hcard) hB
    exact_mod_cast this
  · intro X hX
    have hXV : ∀ v ∈ X, v ∈ G.vertices := fun v hv => (mem_sdiff.1 (hX hv)).1
    have hXm : ∀ v ∈ X, v ∉ c.marks G τ b t := fun v hv h =>
      (mem_sdiff.1 (hX hv)).2 (mem_union_left _ h)
    have hRX : ∀ v ∈ X, c.retained v =
        b' v + ∑ u ∈ guideChildren (c.guide G τ) v, c.retained u := by
      intro v hv
      have hv' : v ∈ insert (dummy G) G.vertices := mem_insert_of_mem (hXV v hv)
      have hnt : ¬ t < b' v + ∑ u ∈ guideChildren (c.guide G τ) v, c.retained u :=
        fun h => hXm v hv ((hmarks v).2 ⟨hv', h⟩)
      rw [hret' v hv', if_neg hnt]
    have hA := clauseA (c.guide G τ) c.retained b' t X hRX
      (fun v hv => by
        have hv' : v ∈ insert (dummy G) G.vertices := mem_insert_of_mem (hXV v hv)
        have hnt : ¬ t < b' v + ∑ u ∈ guideChildren (c.guide G τ) v, c.retained u :=
          fun h => hXm v hv ((hmarks v).2 ⟨hv', h⟩)
        rw [hRX v hv]; omega)
      (fun u hu => guide_in G τ c hpart hmerge hrep hjoin hjex hfset h0 (hXV u hu))
    have hsum : ∑ v ∈ X, b' v = mass b X := by
      unfold mass
      apply sum_congr rfl
      intro v hv
      simp only [hb']
      rw [if_neg (fun (h : v = dummy G) => hdum (h ▸ hXV v hv))]
    rw [hsum] at hA
    exact_mod_cast hA
