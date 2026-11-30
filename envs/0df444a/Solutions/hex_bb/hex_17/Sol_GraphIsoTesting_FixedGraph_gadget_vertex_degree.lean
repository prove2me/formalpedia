-- Prove2me | solution 1 for GraphIsoTesting.FixedGraph.gadget_vertex_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:58:07.060016+00:00
-- url     : https://prove2.me/submissions/24f32baf-5c10-4b39-a7b8-183d1a17f8e6

import Mathlib
import Definitions.hex_53.hex_f6.Def_GraphIsoTesting_FixedGraph_ParityGadget

namespace GraphIsoTesting.FixedGraph

variable {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A)

theorem GAD_rowColumn_mem (j : Fin m) (l : Fin 3) : A j (rowColumn A h j l) ≠ 0 := by
  classical
  unfold rowColumn
  exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ (h.1 j) l)).2

theorem GAD_rowColumn_inj (j : Fin m) : Function.Injective (rowColumn A h j) := by
  classical
  unfold rowColumn
  exact (Finset.orderEmbOfFin _ _).injective

theorem GAD_rowColumn_surj (j : Fin m) (i : Fin k) (hi : A j i ≠ 0) :
    ∃ l, rowColumn A h j l = i := by
  classical
  unfold rowColumn
  have hmem : i ∈ (Finset.univ.filter fun i => A j i ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have h2 : i ∈ Set.range ((Finset.univ.filter fun i => A j i ≠ 0).orderEmbOfFin (h.1 j)) := by
    rw [Finset.range_orderEmbOfFin]; exact hmem
  exact h2

theorem GAD_occ_fst (i : Fin k) (z : Fin 6) :
    (occurrence A h i z).1 = ((Finset.univ.filter fun j => A j i ≠ 0).orderIsoOfFin (h.2 i) z).val := by
  classical
  unfold occurrence
  rfl


theorem GAD_occ_fst_mem (i : Fin k) (z : Fin 6) : A (occurrence A h i z).1 i ≠ 0 := by
  classical
  rw [GAD_occ_fst]
  exact (Finset.mem_filter.mp ((Finset.univ.filter fun j => A j i ≠ 0).orderIsoOfFin (h.2 i) z).2).2

theorem GAD_occ_fst_inj (i : Fin k) (z z' : Fin 6)
    (hz : (occurrence A h i z).1 = (occurrence A h i z').1) : z = z' := by
  classical
  rw [GAD_occ_fst, GAD_occ_fst] at hz
  exact ((Finset.univ.filter fun j => A j i ≠ 0).orderIsoOfFin (h.2 i)).injective (Subtype.ext hz)

theorem GAD_occ_surj (i : Fin k) (j : Fin m) (hj : A j i ≠ 0) :
    ∃ z, (occurrence A h i z).1 = j := by
  classical
  have hmem : j ∈ (Finset.univ.filter fun j => A j i ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  refine ⟨((Finset.univ.filter fun j => A j i ≠ 0).orderIsoOfFin (h.2 i)).symm ⟨j, hmem⟩, ?_⟩
  rw [GAD_occ_fst]
  simp

theorem GAD_occ_spec (i : Fin k) (z : Fin 6) :
    rowColumn A h (occurrence A h i z).1 (occurrence A h i z).2 = i := by
  classical
  unfold occurrence rowColumn
  dsimp only
  rw [← Finset.coe_orderIsoOfFin_apply]
  erw [OrderIso.apply_symm_apply]

theorem GAD_ma_length (l : Fin 3) (t : Bit) : (matchingAlphas l t).length = 2 := by
  revert l t; decide

theorem GAD_ma_nodup (l : Fin 3) (t : Bit) : (matchingAlphas l t).Nodup := by
  revert l t; decide

theorem GAD_mem_ma (l : Fin 3) (t : Bit) (a : Fin 4) :
    a ∈ matchingAlphas l t ↔ alphaBit a l = t := by
  simp [matchingAlphas]

theorem GAD_bit_add_eq (x y s : Bit) : x + y = s ↔ x = s + y := by
  constructor
  · intro e; rw [← e, add_assoc, ← two_mul]; simp [show (2 : Bit) = 0 from rfl]
  · intro e; rw [e, add_assoc, ← two_mul]; simp [show (2 : Bit) = 0 from rfl]

variable (b : Fin m → Bit)

theorem GAD_adj_var (i : Fin k) (u : GadgetVertex m k) :
    (gadgetGraph A h b).Adj (variableAnchor i) u ↔ ∃ s, u = valueVertex i s := by
  rcases u with ((i' | ⟨i', s⟩) | (j | ⟨j, a⟩)) <;>
    simp [gadgetGraph, SimpleGraph.fromRel_adj, gadgetEdge, variableAnchor, valueVertex, eq_comm]

theorem GAD_adj_con (j : Fin m) (u : GadgetVertex m k) :
    (gadgetGraph A h b).Adj (constraintAnchor j) u ↔ ∃ a, u = assignmentVertex j a := by
  rcases u with ((i' | ⟨i', s⟩) | (j' | ⟨j', a⟩)) <;>
    simp [gadgetGraph, SimpleGraph.fromRel_adj, gadgetEdge, constraintAnchor, assignmentVertex, eq_comm]

theorem GAD_adj_asg (j : Fin m) (a : Fin 4) (u : GadgetVertex m k) :
    (gadgetGraph A h b).Adj (assignmentVertex j a) u ↔
      u = constraintAnchor j ∨ ∃ l, u = valueVertex (rowColumn A h j l) (alphaBit a l + b j) := by
  rcases u with ((i' | ⟨i', s⟩) | (j' | ⟨j', a'⟩))
  · simp [gadgetGraph, SimpleGraph.fromRel_adj, gadgetEdge, constraintAnchor, assignmentVertex, valueVertex]
  · simp [gadgetGraph, SimpleGraph.fromRel_adj, gadgetEdge, constraintAnchor, assignmentVertex, valueVertex]
    constructor
    · rintro ⟨l, h1, h2⟩; exact ⟨l, h1.symm, h2.symm⟩
    · rintro ⟨l, h1, h2⟩; exact ⟨l, h1.symm, h2.symm⟩
  · simp [gadgetGraph, SimpleGraph.fromRel_adj, gadgetEdge, constraintAnchor, assignmentVertex, valueVertex, eq_comm]
  · simp [gadgetGraph, SimpleGraph.fromRel_adj, gadgetEdge, constraintAnchor, assignmentVertex, valueVertex]

theorem GAD_adj_val (i : Fin k) (s : Bit) (u : GadgetVertex m k) :
    (gadgetGraph A h b).Adj (valueVertex i s) u ↔
      u = variableAnchor i ∨ ∃ j a l, u = assignmentVertex j a ∧ rowColumn A h j l = i ∧
        alphaBit a l + b j = s := by
  rcases u with ((i' | ⟨i', s'⟩) | (j' | ⟨j', a'⟩))
  · simp [gadgetGraph, SimpleGraph.fromRel_adj, gadgetEdge, variableAnchor, assignmentVertex, valueVertex, eq_comm]
  · simp [gadgetGraph, SimpleGraph.fromRel_adj, gadgetEdge, variableAnchor, assignmentVertex, valueVertex]
  · simp [gadgetGraph, SimpleGraph.fromRel_adj, gadgetEdge, variableAnchor, assignmentVertex, valueVertex]
  · simp [gadgetGraph, SimpleGraph.fromRel_adj, gadgetEdge, variableAnchor, assignmentVertex, valueVertex]

theorem GAD_valid_var (i : Fin k) : ∃ r : ℕ, r ≤ 13 ∧
    (∀ p : Fin 13, gadgetOracle A h b (variableAnchor i, p) ≠ none ↔ p.val < r) ∧
    (∀ u, (gadgetGraph A h b).Adj (variableAnchor i) u ↔ ∃ p : Fin 13, gadgetOracle A h b (variableAnchor i, p) = some u) ∧
    (∀ (p p' : Fin 13) (u : GadgetVertex m k), gadgetOracle A h b (variableAnchor i, p) = some u →
      gadgetOracle A h b (variableAnchor i, p') = some u → p = p') := by
  refine ⟨2, by norm_num, ?_, ?_, ?_⟩
  · intro p
    simp only [variableAnchor, gadgetOracle]
    split_ifs <;> simp <;> omega
  · intro u
    rw [GAD_adj_var]
    constructor
    · rintro ⟨s, rfl⟩
      fin_cases s
      · exact ⟨0, by simp [variableAnchor, gadgetOracle]; rfl⟩
      · exact ⟨1, by simp [variableAnchor, gadgetOracle]; rfl⟩
    · rintro ⟨p, hp⟩
      simp only [variableAnchor, gadgetOracle] at hp
      split_ifs at hp <;> simp at hp
      · exact ⟨0, hp.symm⟩
      · exact ⟨1, hp.symm⟩
  · intro p p' u hp hp'
    simp only [variableAnchor, gadgetOracle] at hp hp'
    apply Fin.ext
    split_ifs at hp hp' <;> simp [valueVertex] at hp hp' <;> subst hp <;> simp_all <;> omega

theorem GAD_valid_con (j : Fin m) : ∃ r : ℕ, r ≤ 13 ∧
    (∀ p : Fin 13, gadgetOracle A h b (constraintAnchor j, p) ≠ none ↔ p.val < r) ∧
    (∀ u, (gadgetGraph A h b).Adj (constraintAnchor j) u ↔ ∃ p : Fin 13, gadgetOracle A h b (constraintAnchor j, p) = some u) ∧
    (∀ (p p' : Fin 13) (u : GadgetVertex m k), gadgetOracle A h b (constraintAnchor j, p) = some u →
      gadgetOracle A h b (constraintAnchor j, p') = some u → p = p') := by
  refine ⟨4, by norm_num, ?_, ?_, ?_⟩
  · intro p
    simp only [constraintAnchor, gadgetOracle]
    split_ifs <;> simp <;> omega
  · intro u
    rw [GAD_adj_con]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨⟨a.val, by omega⟩, ?_⟩
      simp [constraintAnchor, gadgetOracle]
    · rintro ⟨p, hp⟩
      simp only [constraintAnchor, gadgetOracle] at hp
      split_ifs at hp with h1 <;> simp at hp
      exact ⟨_, hp.symm⟩
  · intro p p' u hp hp'
    simp only [constraintAnchor, gadgetOracle] at hp hp'
    split_ifs at hp hp' <;> simp at hp hp'
    subst hp
    simp [assignmentVertex] at hp'
    exact Fin.ext hp'.symm

theorem GAD_valid_asg (j : Fin m) (a : Fin 4) : ∃ r : ℕ, r ≤ 13 ∧
    (∀ p : Fin 13, gadgetOracle A h b (assignmentVertex j a, p) ≠ none ↔ p.val < r) ∧
    (∀ u, (gadgetGraph A h b).Adj (assignmentVertex j a) u ↔ ∃ p : Fin 13, gadgetOracle A h b (assignmentVertex j a, p) = some u) ∧
    (∀ (p p' : Fin 13) (u : GadgetVertex m k), gadgetOracle A h b (assignmentVertex j a, p) = some u →
      gadgetOracle A h b (assignmentVertex j a, p') = some u → p = p') := by
  refine ⟨4, by norm_num, ?_, ?_, ?_⟩
  · intro p
    simp only [assignmentVertex, gadgetOracle]
    split_ifs <;> simp <;> omega
  · intro u
    rw [GAD_adj_asg]
    constructor
    · rintro (rfl | ⟨l, rfl⟩)
      · exact ⟨3, by simp [assignmentVertex, gadgetOracle]⟩
      · refine ⟨⟨l.val, by omega⟩, ?_⟩
        simp [assignmentVertex, gadgetOracle]
    · rintro ⟨p, hp⟩
      simp only [assignmentVertex, gadgetOracle] at hp
      split_ifs at hp with h1 h2 <;> simp at hp
      · exact Or.inr ⟨_, hp.symm⟩
      · exact Or.inl hp.symm
  · intro p p' u hp hp'
    simp only [assignmentVertex, gadgetOracle] at hp hp'
    split_ifs at hp hp' with h1 h2 h3 h4 h5 <;> simp at hp hp' <;> subst hp <;>
      simp [valueVertex, constraintAnchor] at hp'
    · have := GAD_rowColumn_inj A h j hp'.1
      apply Fin.ext; simpa using this.symm
    · apply Fin.ext; omega

theorem GAD_valid_val (i : Fin k) (s : Bit) : ∃ r : ℕ, r ≤ 13 ∧
    (∀ p : Fin 13, gadgetOracle A h b (valueVertex i s, p) ≠ none ↔ p.val < r) ∧
    (∀ u, (gadgetGraph A h b).Adj (valueVertex i s) u ↔ ∃ p : Fin 13, gadgetOracle A h b (valueVertex i s, p) = some u) ∧
    (∀ (p p' : Fin 13) (u : GadgetVertex m k), gadgetOracle A h b (valueVertex i s, p) = some u →
      gadgetOracle A h b (valueVertex i s, p') = some u → p = p') := by
  refine ⟨13, le_refl _, ?_, ?_, ?_⟩
  · intro p
    simp only [valueVertex, gadgetOracle]
    simp only [p.isLt, iff_true]
    split_ifs with hp
    · have hl := GAD_ma_length (occurrence A h i ⟨p.val / 2, by omega⟩).2
        (s + b (occurrence A h i ⟨p.val / 2, by omega⟩).1)
      have h2 : p.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
      rw [List.getElem?_eq_getElem (by rw [hl]; exact h2)]; simp
    · simp
  · intro u
    rw [GAD_adj_val]
    constructor
    · rintro (rfl | ⟨j, a, l, rfl, hl, ha⟩)
      · exact ⟨12, by simp [valueVertex, gadgetOracle]⟩
      · have hji : A j i ≠ 0 := hl ▸ GAD_rowColumn_mem A h j l
        obtain ⟨z, hz⟩ := GAD_occ_surj A h i j hji
        have hpos : (occurrence A h i z).2 = l := by
          apply GAD_rowColumn_inj A h j
          have := GAD_occ_spec A h i z
          rw [hz] at this
          rw [this, hl]
        have hmem : a ∈ matchingAlphas l (s + b j) := by
          rw [GAD_mem_ma]; exact (GAD_bit_add_eq _ _ _).1 ha
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
        have hidx2 : idx < 2 := by rw [GAD_ma_length] at hidx; exact hidx
        refine ⟨⟨2 * z.val + idx, by omega⟩, ?_⟩
        have hz2 : (⟨(2 * z.val + idx) / 2, by omega⟩ : Fin 6) = z := by
          apply Fin.ext; simp; omega
        have hm2 : (2 * z.val + idx) % 2 = idx := by omega
        simp only [valueVertex, gadgetOracle, show 2 * z.val + idx < 12 by omega, dif_pos]
        simp only [hz2, hm2, hz, hpos]
        rw [List.getElem?_eq_getElem hidx, hget]
        rfl
    · rintro ⟨p, hp⟩
      simp only [valueVertex, gadgetOracle] at hp
      split_ifs at hp with hp12
      · right
        set occ := occurrence A h i ⟨p.val / 2, by omega⟩ with hocc
        obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hp
        have hmem := List.mem_of_getElem? ha
        rw [GAD_mem_ma] at hmem
        refine ⟨occ.1, a, occ.2, rfl, GAD_occ_spec A h i _, ?_⟩
        exact (GAD_bit_add_eq _ _ _).2 hmem
      · left; simp at hp; exact hp.symm
  · intro p p' u hp hp'
    simp only [valueVertex, gadgetOracle] at hp hp'
    split_ifs at hp hp' with h1 h2 h2
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hp
      obtain ⟨a', ha', he⟩ := Option.map_eq_some_iff.mp hp'
      simp only [assignmentVertex, Sum.inr.injEq, Prod.mk.injEq] at he
      have hz := GAD_occ_fst_inj A h i _ _ he.1
      have hz' : p.val / 2 = p'.val / 2 := by
        have := congrArg Fin.val hz; simpa using this.symm
      have hzz : (⟨p'.val / 2, by omega⟩ : Fin 6) = ⟨p.val / 2, by omega⟩ := Fin.ext hz'.symm
      rw [hzz, he.2] at ha'
      have hl := GAD_ma_length (occurrence A h i ⟨p.val / 2, by omega⟩).2
        (s + b (occurrence A h i ⟨p.val / 2, by omega⟩).1)
      have hinj := (List.getElem?_inj (show p.val % 2 < _ by rw [hl]; exact Nat.mod_lt _ (by norm_num))
        (GAD_ma_nodup _ _)).1 (ha.trans ha'.symm)
      apply Fin.ext; omega
    · obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp hp
      simp at hp'; subst hp'; simp [assignmentVertex, variableAnchor] at he
    · obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp hp'
      simp at hp; subst hp; simp [assignmentVertex, variableAnchor] at he
    · apply Fin.ext; omega

theorem GAD_valid : ValidOracle (gadgetGraph A h b) 13 (gadgetOracle A h b) := by
  intro v
  rcases v with ((i | ⟨i, s⟩) | (j | ⟨j, a⟩))
  · exact GAD_valid_var A h b i
  · exact GAD_valid_val A h b i s
  · exact GAD_valid_con A h b j
  · exact GAD_valid_asg A h b j a

theorem GAD_card_nbr {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ) (o : IncidenceOracle V d)
    (v : V) (r : ℕ) (hr : r ≤ d) (h1 : ∀ p : Fin d, o (v, p) ≠ none ↔ p.val < r)
    (h2 : ∀ u, G.Adj v u ↔ ∃ p : Fin d, o (v, p) = some u)
    (h3 : ∀ (p p' : Fin d) (u : V), o (v, p) = some u → o (v, p') = some u → p = p') :
    vertexDegree G v = r := by
  classical
  unfold vertexDegree
  have key : (Finset.univ.filter fun p : Fin d => p.val < r).card = (G.neighborFinset v).card := by
    refine Finset.card_bij (fun p hp => (o (v, p)).get (Option.isSome_iff_ne_none.mpr
      ((h1 p).2 (Finset.mem_filter.mp hp).2))) ?_ ?_ ?_
    · intro p hp
      rw [SimpleGraph.mem_neighborFinset, h2]
      exact ⟨p, by simp⟩
    · intro p hp p' hp' he
      exact h3 p p' _ (Option.some_get _).symm (by rw [he]; exact (Option.some_get _).symm)
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset, h2] at hu
      obtain ⟨p, hp⟩ := hu
      have hlt : p.val < r := (h1 p).1 (by rw [hp]; simp)
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by simp [hp]⟩
  rw [← key]
  have := @Fin.card_filter_val_lt d r
  convert this using 1
  · omega

theorem GAD_degree :
    (∀ i : Fin k, vertexDegree (gadgetGraph A h b) (variableAnchor i) = 2) ∧
    (∀ (i : Fin k) (s : Bit), vertexDegree (gadgetGraph A h b) (valueVertex i s) = 13) ∧
    (∀ j : Fin m, vertexDegree (gadgetGraph A h b) (constraintAnchor j) = 4) ∧
    (∀ (j : Fin m) (a : Fin 4), vertexDegree (gadgetGraph A h b) (assignmentVertex j a) = 4) := by
  refine ⟨fun i => ?_, fun i s => ?_, fun j => ?_, fun j a => ?_⟩
  · obtain ⟨r, hr, h1, h2, h3⟩ := GAD_valid_var A h b i
    have e1 := (h1 1).1 (by simp [variableAnchor, gadgetOracle])
    have e2 := (h1 2).not.1 (by simp [variableAnchor, gadgetOracle])
    simp at e1 e2
    rw [GAD_card_nbr _ _ _ _ r hr h1 h2 h3]; omega
  · obtain ⟨r, hr, h1, h2, h3⟩ := GAD_valid_val A h b i s
    have e1 := (h1 12).1 (by simp [valueVertex, gadgetOracle])
    simp at e1
    rw [GAD_card_nbr _ _ _ _ r hr h1 h2 h3]; omega
  · obtain ⟨r, hr, h1, h2, h3⟩ := GAD_valid_con A h b j
    have e1 := (h1 3).1 (by simp [constraintAnchor, gadgetOracle])
    have e2 := (h1 4).not.1 (by simp [constraintAnchor, gadgetOracle])
    simp at e1 e2
    rw [GAD_card_nbr _ _ _ _ r hr h1 h2 h3]; omega
  · obtain ⟨r, hr, h1, h2, h3⟩ := GAD_valid_asg A h b j a
    have e1 := (h1 3).1 (by simp [assignmentVertex, gadgetOracle])
    have e2 := (h1 4).not.1 (by simp [assignmentVertex, gadgetOracle])
    simp at e1 e2
    rw [GAD_card_nbr _ _ _ _ r hr h1 h2 h3]; omega

end GraphIsoTesting.FixedGraph

open GraphIsoTesting.FixedGraph

theorem solution {m k : ℕ} (A : BinaryMatrix m k) (h : Sparse36 A)
    (b : Fin m → Bit) :
    (∀ i : Fin k, vertexDegree (gadgetGraph A h b) (variableAnchor i) = 2) ∧
    (∀ (i : Fin k) (s : Bit), vertexDegree (gadgetGraph A h b) (valueVertex i s) = 13) ∧
    (∀ j : Fin m, vertexDegree (gadgetGraph A h b) (constraintAnchor j) = 4) ∧
    (∀ (j : Fin m) (a : Fin 4), vertexDegree (gadgetGraph A h b) (assignmentVertex j a) = 4) :=
  GAD_degree A h b
