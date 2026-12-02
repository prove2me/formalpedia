-- Prove2me | solution 1 for QGraphColl.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:19:22.085693+00:00
-- url     : https://prove2.me/submissions/61916358-ea76-4bc8-8cf4-8057ad015c27

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace R9d9bRuntimeGraph
variable {V : Type*} [Fintype V]
private def nbr (G : SimpleGraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun w => G.Adj v w
private def deg (G : SimpleGraph V) (v : V) : ℕ := (nbr G v).card
private def marked (x : V → Bool) : Finset V := Finset.univ.filter fun v => x v = true
variable [DecidableEq V]
private def vol (G : SimpleGraph V) (S : Finset V) (x : V → Bool) : ℕ :=
  ∑ v ∈ S ∩ marked x, deg G v
end R9d9bRuntimeGraph
open R9d9bRuntimeGraph

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (x : V → Bool) :
    (∀ S : Finset V, vol G S x = ∑ u, (nbr G u ∩ S ∩ marked x).card) ∧
    (∀ (t : ℕ) (Gs : Fin t → SimpleGraph V), Pairwise (fun i j => Disjoint (Gs i) (Gs j)) →
      (⨆ i, Gs i) = G → ∀ S : Finset V, vol G S x = ∑ i, vol (Gs i) S x) := by
  classical
  constructor
  · intro S
    have hcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S ∩ marked x) (t := Finset.univ) G.Adj
    calc
      vol G S x = ∑ u, ((S ∩ marked x).filter fun v => G.Adj v u).card := by
        simpa only [vol, deg, nbr, Finset.bipartiteAbove, Finset.bipartiteBelow] using hcount
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u hu
        congr 1
        ext v
        simp [nbr, G.adj_comm, and_assoc, and_left_comm, and_comm]
  · intro t Gs hdisj hsup S
    have hdeg : ∀ v, deg G v = ∑ i, deg (Gs i) v := by
      intro v
      have hd : (↑(Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint
          (fun i => nbr (Gs i) v) := by
        intro i hi j hj hij
        apply Finset.disjoint_left.mpr
        intro a hai haj
        have hiadj : (Gs i).Adj v a := by simpa [nbr] using hai
        have hjadj : (Gs j).Adj v a := by simpa [nbr] using haj
        exact (hdisj hij).le_bot ⟨hiadj, hjadj⟩
      have hu : Finset.univ.biUnion (fun i => nbr (Gs i) v) = nbr G v := by
        ext a
        simp [nbr, ← hsup, SimpleGraph.iSup_adj]
      dsimp only [deg]
      rw [← hu, Finset.card_biUnion hd]
    simp_rw [vol, hdeg]
    rw [Finset.sum_comm]

#print axioms solution
