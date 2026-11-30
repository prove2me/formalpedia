-- Prove2me | solution 1 for EvenCycleTuran.C4Count.kkk_free
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T18:08:28.930115+00:00
-- url     : https://prove2.me/submissions/24ed0a66-5f1e-4554-bd6a-096d42a7409e

import Definitions.hex_8e.hex_74.Def_EvenCycleTuran_C4Count_Setting
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.EquivFin

open Finset SimpleGraph Filter Topology
namespace EvenCycleTuran.C4Count

/-- §4.1, p. 13: a C₂ₖ-free graph is `K_{k,k}`-free, so any `k` vertices have at most `k − 1`
common neighbours. -/
theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 2 ≤ k) (hG : (cycleGraph (2 * k)).Free G)
    (S : Finset V) (hS : #S = k) :
    #(commonNbrs G S) ≤ k - 1 := by
  classical
  by_contra! h
  obtain ⟨B,hB,hBc⟩ := Finset.exists_subset_card_eq (show k ≤ (commonNbrs G S).card by omega)
  let e := (Finset.equivFinOfCardEq hS).symm
  let f := (Finset.equivFinOfCardEq hBc).symm
  have common (b : B) (s : S) : G.Adj b.1 s.1 := by
    have hb := hB b.2
    simp only [commonNbrs,Finset.mem_filter,Finset.mem_univ,true_and] at hb
    first | exact hb s.1 s.2 | exact SimpleGraph.Adj.symm (hb s.1 s.2)
  let div2 (i : Fin (2*k)) : Fin k := ⟨i.val / 2,by have hi := i.isLt; omega⟩
  let F (i : Fin (2*k)) : V :=
    if i.val % 2 = 0 then (e (div2 i)).1 else (f (div2 i)).1
  have hdiv (a b : Fin (2*k)) (h : div2 a = div2 b)
      (hp : a.val % 2 = b.val % 2) : a = b := by
    have hd : a.val / 2 = b.val / 2 := congrArg Fin.val h
    apply Fin.ext
    omega
  have hv : Function.Injective F := by
    intro a b hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0 <;> simp only [F,ha,hb,if_true,if_false] at hab
    · exact hdiv a b (e.injective (Subtype.ext hab)) (ha.trans hb.symm)
    · exact (G.irrefl (hab ▸ common (f (div2 b)) (e (div2 a)))).elim
    · exact (G.irrefl (hab ▸ common (f (div2 a)) (e (div2 b)))).elim
    · exact hdiv a b (f.injective (Subtype.ext hab)) (by omega)
  have near (a b : Fin (2*k)) (h : (a-b).val = 1) :
      a.val % 2 ≠ b.val % 2 := by
    have eq := Fin.intCast_val_sub_eq_sub_add_ite a b
    rw [h] at eq
    have ha := a.isLt
    have hb := b.isLt
    by_cases hr : b ≤ a
    · rw [if_pos hr] at eq
      omega
    · rw [if_neg hr] at eq
      omega
  apply hG
  refine ⟨⟨⟨F,?_⟩,hv⟩⟩
  intro a b hab
  have hn : a.val % 2 ≠ b.val % 2 := by
    rcases SimpleGraph.cycleGraph_adj'.mp hab with h | h
    · exact near a b h
    · exact (near b a h).symm
  by_cases ha : a.val % 2 = 0
  · have hb : b.val % 2 ≠ 0 := by omega
    simpa only [F,ha,hb,if_true,if_false] using SimpleGraph.Adj.symm (common (f (div2 b)) (e (div2 a)))
  · have hb : b.val % 2 = 0 := by omega
    simpa only [F,ha,hb,if_true,if_false] using common (f (div2 a)) (e (div2 b))


end EvenCycleTuran.C4Count
