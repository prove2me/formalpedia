-- Prove2me | solution 1 for SunMinCut.Cactus.lemma_G_10
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:10:43.463284+00:00
-- url     : https://prove2.me/submissions/04ced9c0-4b82-470e-b710-64de7a20b56a

import Mathlib
import Definitions.hex_cc.hex_e6.Def_SunMinCut_Cactus_Graph
import Definitions.hex_2b.hex_bf.Def_SunMinCut_Cactus_CactusGraph
import Definitions.hex_72.hex_10.Def_SunMinCut_Cactus_Intervals

section
open CombOpt.MinCut

namespace SunMinCut.Dev.G10
open SunMinCut.Cactus

variable {n m : ℕ}

lemma exists_min (G : Graph n m) (hn : 2 ≤ n) :
    ∃ S, Nontriv S ∧ cutw G S = lam G ∧ G.globalMinCut = ((lam G : ℝ) : WithTop ℝ) ∧
      ∀ S', Nontriv S' → lam G ≤ cutw G S' := by
  have hne : (Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty ∧ S ≠ Finset.univ)).Nonempty := by
    refine ⟨{⟨0, by omega⟩}, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_nonempty, true_and]
    intro h
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    rw [← h] at h1
    simp [Fin.ext_iff] at h1
  obtain ⟨S, hS, hSeq⟩ := Finset.exists_mem_eq_inf _ hne (fun S => ((cutw G S : ℝ) : WithTop ℝ))
  have hlam : G.globalMinCut = ((cutw G S : ℝ) : WithTop ℝ) := by
    unfold CapGraph.globalMinCut; convert hSeq using 2 <;> first | rfl | (ext; simp [Nontriv]) | skip
  have hl : lam G = cutw G S := by
    unfold lam; rw [hlam]; rfl
  have hS2 := (Finset.mem_filter.1 hS).2
  refine ⟨S, hS2, hl.symm, by rw [hlam, hl], ?_⟩
  intro S' hS'
  have : G.globalMinCut ≤ ((cutw G S' : ℝ) : WithTop ℝ) := by
    unfold CapGraph.globalMinCut
    convert Finset.inf_le (f := fun S => ((cutw G S : ℝ) : WithTop ℝ))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'⟩) using 2 <;> first | rfl | (ext; simp [Nontriv]) | skip
  rw [hlam] at this
  rw [hl]
  exact_mod_cast this

lemma isMinCut_iff (G : Graph n m) (hn : 2 ≤ n) (S : Finset (Fin n)) :
    IsMinCut G S ↔ Nontriv S ∧ cutw G S = lam G := by
  obtain ⟨_, _, _, h, _⟩ := exists_min G hn
  unfold IsMinCut
  rw [h]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, by exact_mod_cast b⟩
  · rintro ⟨a, b⟩; exact ⟨a, by rw [b]⟩

lemma mem_delta_iff (G : Graph n m) (S : Finset (Fin n)) (e : Fin m) (x y : Fin n)
    (h : G.ends e = s(x, y)) :
    e ∈ G.delta S ↔ (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S) := by
  simp only [CapGraph.delta, Finset.mem_filter, Finset.mem_univ, true_and, h, Sym2.mem_iff]
  constructor
  · rintro ⟨⟨a, ha, haS⟩, ⟨b, hb, hbS⟩⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨x, Or.inl rfl, h1⟩, ⟨y, Or.inr rfl, h2⟩⟩
    · exact ⟨⟨y, Or.inr rfl, h1⟩, ⟨x, Or.inl rfl, h2⟩⟩

lemma cutw_submod (G : Graph n m) (hnn : ∀ e, 0 ≤ G.u e) (A B : Finset (Fin n)) :
    cutw G (A ∩ B) + cutw G (A ∪ B) ≤ cutw G A + cutw G B := by
  classical
  have key : ∀ S, cutw G S = ∑ e, if e ∈ G.delta S then G.u e else 0 := by
    intro S
    unfold cutw CapGraph.uSum
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1
    ext e; simp
  rw [key, key, key, key, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (G.ends e)
  have h : G.ends e = s(x, y) := hxy.symm
  have hu := hnn e
  simp only [mem_delta_iff G _ e x y h, Finset.mem_inter, Finset.mem_union]
  by_cases h1 : x ∈ A <;> by_cases h2 : y ∈ A <;> by_cases h3 : x ∈ B <;> by_cases h4 : y ∈ B <;>
    simp [h1, h2, h3, h4] <;> linarith

lemma object_nonempty (G : Graph n m) (Z : Finset (Fin n)) (hZ : IsObject G Z) : Z.Nonempty := by
  classical
  rcases hZ with ⟨v, rfl⟩ | ⟨e, rfl⟩
  · exact Finset.singleton_nonempty v
  · obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (G.ends e)
    refine ⟨x, ?_⟩
    simp only [recordEnds, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hxy]; simp

lemma inter_feasible (G : Graph n m) (hn : 2 ≤ n) (hpos : Positive G) (r : Fin n)
    (Z S1 S2 : Finset (Fin n)) (hZ : Z.Nonempty)
    (h1 : S1 ∈ feasible {S | IsMinCut G S} r Z) (h2 : S2 ∈ feasible {S | IsMinCut G S} r Z) :
    S1 ∩ S2 ∈ feasible {S | IsMinCut G S} r Z := by
  obtain ⟨hm1, hr1, hZ1⟩ := h1
  obtain ⟨hm2, hr2, hZ2⟩ := h2
  rw [Set.mem_setOf_eq, isMinCut_iff G hn] at hm1 hm2
  obtain ⟨_, _, _, _, hmin⟩ := exists_min G hn
  have nt_inter : Nontriv (S1 ∩ S2) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨z, hz⟩ := hZ
      exact ⟨z, Finset.mem_inter.2 ⟨hZ1 hz, hZ2 hz⟩⟩
    · intro h
      have : r ∈ S1 ∩ S2 := by rw [h]; exact Finset.mem_univ _
      exact hr1 (Finset.mem_inter.1 this).1
  have nt_union : Nontriv (S1 ∪ S2) := by
    refine ⟨?_, ?_⟩
    · exact hm1.1.1.mono Finset.subset_union_left
    · intro h
      have : r ∈ S1 ∪ S2 := by rw [h]; exact Finset.mem_univ _
      rcases Finset.mem_union.1 this with h' | h'
      · exact hr1 h'
      · exact hr2 h'
  have hsub := cutw_submod G (fun e => (hpos e).le) S1 S2
  have hi := hmin _ nt_inter
  have hu := hmin _ nt_union
  have heq : cutw G (S1 ∩ S2) = lam G := by linarith [hm1.2, hm2.2]
  refine ⟨?_, fun h => hr1 (Finset.mem_inter.1 h).1, fun z hz => Finset.mem_inter.2 ⟨hZ1 hz, hZ2 hz⟩⟩
  rw [Set.mem_setOf_eq, isMinCut_iff G hn]
  exact ⟨nt_inter, heq⟩

lemma exists_least (G : Graph n m) (hn : 2 ≤ n) (hpos : Positive G) (r : Fin n)
    (Z : Finset (Fin n)) (hZ : Z.Nonempty) (hne : (feasible {S | IsMinCut G S} r Z).Nonempty) :
    ∃ S, IsLeast' (feasible {S | IsMinCut G S} r Z) S := by
  obtain ⟨S0, hS0, hmin⟩ := Set.exists_min_image (feasible {S | IsMinCut G S} r Z)
    (fun S => S.card) (Set.toFinite _) hne
  refine ⟨S0, hS0, fun S' hS' => ?_⟩
  have hi := inter_feasible G hn hpos r Z S0 S' hZ hS0 hS'
  have h1 := hmin _ hi
  have h2 : S0 ∩ S' ⊆ S0 := Finset.inter_subset_left
  have h3 : S0 ∩ S' = S0 := Finset.eq_of_subset_of_card_le h2 h1
  rw [← h3]
  exact Finset.inter_subset_right

end SunMinCut.Dev.G10

namespace SunMinCut.Cactus
open SunMinCut.Dev.G10

theorem chk_lemma_G_10 (n m : ℕ) (hn : 2 ≤ n) (G : Graph n m) (hpos : Positive G)
    (hconn : Connected G) (hagg : Aggregated G) (r : Fin n) (L : ℕ) (qs es : Fin L → ℕ)
    (K : ∀ j, MGraph (qs j) (es j)) (π : ∀ j, Fin n → Fin (qs j))
    (hK : ∀ j, (K j).IsCactus ∧ Function.Surjective (π j)) :
    (∀ Z, IsObject G Z → (feasible {S | IsMinCut G S} r Z).Nonempty →
      ∃! S, IsLeast' (feasible {S | IsMinCut G S} r Z) S) ∧
    ((∀ S, IsMinCut G S → ∃ j, bip S ∈ repCuts (K j) (π j)) →
      (∀ Z, IsObject G Z → ∀ A : Fin L → Option (Finset (Fin n)),
        (∀ j, (A j = none ↔
            feasible {S | bip S ∈ repCuts (K j) (π j) ∧ cutw G S = lam G} r Z = ∅) ∧
          ∀ S, A j = some S →
            IsLeast' (feasible {S | bip S ∈ repCuts (K j) (π j) ∧ cutw G S = lam G} r Z) S) →
        ∀ j S, A j = some S → (∀ i S', A i = some S' → S.card ≤ S'.card) →
          IsLeast' (feasible {S | IsMinCut G S} r Z) S) ∧
      ∀ Z, IsObject G Z →
        ((∀ j, feasible {S | bip S ∈ repCuts (K j) (π j) ∧ cutw G S = lam G} r Z = ∅) ↔
          feasible {S | IsMinCut G S} r Z = ∅)) := by
  -- local feasible members are global feasible members
  have hloc : ∀ Z, IsObject G Z → ∀ (j : Fin L) S,
      S ∈ feasible {S | bip S ∈ repCuts (K j) (π j) ∧ cutw G S = lam G} r Z →
      S ∈ feasible {S | IsMinCut G S} r Z := by
    intro Z hZ j S hS
    obtain ⟨⟨_, hc⟩, hr, hZS⟩ := hS
    refine ⟨?_, hr, hZS⟩
    rw [Set.mem_setOf_eq, isMinCut_iff G hn]
    refine ⟨⟨?_, ?_⟩, hc⟩
    · obtain ⟨z, hz⟩ := object_nonempty G Z hZ
      exact ⟨z, hZS hz⟩
    · intro h; exact hr (h ▸ Finset.mem_univ r)
  refine ⟨?_, fun hcover => ⟨?_, ?_⟩⟩
  · intro Z hZ hne
    obtain ⟨S, hS⟩ := exists_least G hn hpos r Z (object_nonempty G Z hZ) hne
    refine ⟨S, hS, fun S' hS' => ?_⟩
    exact Finset.Subset.antisymm (hS'.2 S hS.1) (hS.2 S' hS'.1)
  · intro Z hZ A hA j S hAj hmin
    have hSloc := (hA j).2 S hAj
    have hSglob := hloc Z hZ j S hSloc.1
    obtain ⟨Ss, hSs⟩ := exists_least G hn hpos r Z (object_nonempty G Z hZ) ⟨S, hSglob⟩
    have hmc : IsMinCut G Ss := hSs.1.1
    obtain ⟨i, hi⟩ := hcover Ss hmc
    have hSsloc : Ss ∈ feasible {S | bip S ∈ repCuts (K i) (π i) ∧ cutw G S = lam G} r Z :=
      ⟨⟨hi, ((isMinCut_iff G hn Ss).1 hmc).2⟩, hSs.1.2.1, hSs.1.2.2⟩
    have hnn : A i ≠ none := by
      intro hnone
      have := ((hA i).1).1 hnone
      rw [this] at hSsloc
      exact hSsloc
    obtain ⟨S2, hS2⟩ := Option.ne_none_iff_exists'.1 hnn
    have hS2loc := (hA i).2 S2 hS2
    have hS2glob := hloc Z hZ i S2 hS2loc.1
    have e1 : S2 = Ss :=
      Finset.Subset.antisymm (hS2loc.2 Ss hSsloc) (hSs.2 S2 hS2glob)
    have hcard := hmin i S2 hS2
    have hsub : Ss ⊆ S := hSs.2 S hSglob
    have : Ss = S := Finset.eq_of_subset_of_card_le hsub (by rw [e1] at hcard; exact hcard)
    rw [← this]; exact hSs
  · intro Z hZ
    constructor
    · intro hall
      by_contra hne
      obtain ⟨S0, hS0⟩ := Set.nonempty_iff_ne_empty.2 hne
      obtain ⟨Ss, hSs⟩ := exists_least G hn hpos r Z (object_nonempty G Z hZ) ⟨S0, hS0⟩
      obtain ⟨i, hi⟩ := hcover Ss hSs.1.1
      have hSsloc : Ss ∈ feasible {S | bip S ∈ repCuts (K i) (π i) ∧ cutw G S = lam G} r Z :=
        ⟨⟨hi, ((isMinCut_iff G hn Ss).1 hSs.1.1).2⟩, hSs.1.2.1, hSs.1.2.2⟩
      rw [hall i] at hSsloc
      exact hSsloc
    · intro hE j
      apply Set.eq_empty_of_forall_notMem
      intro S hS
      have := hloc Z hZ j S hS
      rw [hE] at this
      exact this

end SunMinCut.Cactus
end

open SunMinCut.Cactus in
theorem solution : type_of% @SunMinCut.Cactus.chk_lemma_G_10 := @SunMinCut.Cactus.chk_lemma_G_10
