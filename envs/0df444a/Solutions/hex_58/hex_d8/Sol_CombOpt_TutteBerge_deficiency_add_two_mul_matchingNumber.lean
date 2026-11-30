-- Prove2me | solution 1 for CombOpt.TutteBerge.deficiency_add_two_mul_matchingNumber
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:22:39.333124+00:00
-- url     : https://prove2.me/submissions/1d136d4d-2243-4a4e-8b7a-4a8c2179015c

import Mathlib
import Definitions.hex_f8.hex_26.Def_CombOpt_TutteBerge_Multigraph
import Definitions.hex_4b.hex_48.Def_CombOpt_TutteBerge_Multigraph_deficiency
import Definitions.hex_49.hex_ba.Def_CombOpt_TutteBerge_Multigraph_matchingNumber

/-!
Informal proof. For a matching `M`, the covered nodes are the disjoint union of the end pairs of
the edges of `M`, each of size 2 (no loops), so `#exposed(M) + 2|M| = |V|`.
Let `M` attain `ν(G)` and `M'` attain `def(G)` (both sets of values are nonempty, and the sizes
are bounded by `|E|`). Then `def(G) ≤ #exposed(M) = |V| − 2ν(G)` and
`def(G) = #exposed(M') = |V| − 2|M'| ≥ |V| − 2ν(G)`.
-/

open CombOpt.TutteBerge

namespace TBDeficiencyAux

variable {V E : Type*} [Fintype V] [DecidableEq V] (G : Multigraph V E) (M : Set E)

open Classical in
/-- Fibre count: if every node of `S` is covered by an `M`-edge whose ends lie in `S`, then
`#S` is twice the number of such edges. -/
lemma card_eq_two_mul [Fintype E] [DecidableEq E] (hM : G.IsMatching M) (S : Finset V)
    (hS : ∀ x ∈ S, ∃ e ∈ M, x ∈ G.ends e ∧ ∀ y ∈ G.ends e, y ∈ S) :
    S.card = 2 * (Finset.univ.filter (fun e => e ∈ M ∧ ∀ y ∈ G.ends e, y ∈ S)).card := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · symm
    rw [Finset.card_empty, mul_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact Or.inr fun e _ h => (Finset.notMem_empty _ (h.2 _ (Sym2.out_fst_mem (G.ends e))))
  have : Nonempty E := ⟨(hS x0 hx0).choose⟩
  choose! f hfM hfx hfS using hS
  set t := Finset.univ.filter (fun e => e ∈ M ∧ ∀ y ∈ G.ends e, y ∈ S)
  have hmaps : ∀ x ∈ S, f x ∈ t := fun x hx => by
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hfM x hx, hfS x hx⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ e ∈ t, (S.filter (fun x => f x = e)).card = 2 := by
    intro e he
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have : S.filter (fun x => f x = e) = (G.ends e).toFinset := by
      ext x
      simp only [Finset.mem_filter, Sym2.mem_toFinset]
      constructor
      · rintro ⟨hx, rfl⟩
        exact hfx x hx
      · intro hx
        have hxS := he.2 x hx
        exact ⟨hxS, hM.2 _ (hfM x hxS) _ he.1 x (hfx x hxS) hx⟩
    rw [this, Sym2.card_toFinset_of_not_isDiag _ (hM.1 e he.1)]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

lemma exposed_add [Fintype E] [DecidableEq E] (hM : G.IsMatching M) :
    (G.exposedNodes M).ncard + 2 * M.ncard = Fintype.card V := by
  classical
  let cov : V → Prop := fun x => ∃ e ∈ M, x ∈ G.ends e
  have hcovcard : (Finset.univ.filter cov).card = 2 * M.ncard := by
    rw [card_eq_two_mul G M hM _ (fun x hx => by
      obtain ⟨e, he, hxe⟩ := (Finset.mem_filter.mp hx).2
      exact ⟨e, he, hxe, fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hy⟩⟩)]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_filter, and_iff_left_iff_imp]
    exact fun he y hy => ⟨e, he, hy⟩
  have hset : G.exposedNodes M = ↑(Finset.univ.filter (fun x => ¬ cov x)) := by
    ext x
    simp [Multigraph.exposedNodes, Multigraph.Covers, cov]
  rw [hset, Set.ncard_coe_finset, ← hcovcard, add_comm]
  exact Finset.card_filter_add_card_filter_not cov

end TBDeficiencyAux

theorem solution {V E : Type*} [Finite V] [Finite E]
    (G : Multigraph V E) : G.deficiency + 2 * G.matchingNumber = Nat.card V := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  set S := {n : ℕ | ∃ M : Set E, G.IsMatching M ∧ M.ncard = n}
  have hSne : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, by simp⟩
  have hSfin : S.Finite := by
    apply (Set.finite_Iic (Nat.card E)).subset
    rintro n ⟨M, -, rfl⟩
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ M)
  obtain ⟨M, hM, hMcard⟩ := hSne.csSup_mem hSfin
  have hν : G.matchingNumber = M.ncard := hMcard.symm
  set D := {n : ℕ | ∃ M : Set E, G.IsMatching M ∧ (G.exposedNodes M).ncard = n}
  have hDne : D.Nonempty := ⟨_, M, hM, rfl⟩
  obtain ⟨M', hM', hM'card⟩ := Nat.sInf_mem hDne
  have hdef : G.deficiency = (G.exposedNodes M').ncard := hM'card.symm
  have h1 : G.deficiency ≤ (G.exposedNodes M).ncard :=
    Nat.sInf_le (show (G.exposedNodes M).ncard ∈ D from ⟨M, hM, rfl⟩)
  have h2 : M'.ncard ≤ G.matchingNumber :=
    le_csSup hSfin.bddAbove (show M'.ncard ∈ S from ⟨M', hM', rfl⟩)
  have e1 := TBDeficiencyAux.exposed_add G M hM
  have e2 := TBDeficiencyAux.exposed_add G M' hM'
  rw [Nat.card_eq_fintype_card]
  omega
