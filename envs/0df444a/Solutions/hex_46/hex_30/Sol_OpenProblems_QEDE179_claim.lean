-- Prove2me | solution 1 for OpenProblems.QEDE179.claim
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T09:45:11.722879+00:00
-- url     : https://prove2.me/submissions/92f5494f-9122-442b-8e5e-c3a0dd5434f2

import Mathlib
import Definitions.hex_c3.hex_12.Def_QED_E179
import Definitions.hex_f8.hex_51.Def_RandAKR_Graph
import Theorems.hex_f5.hex_53.Thm_RandAKR_theorem_1
namespace RandAKR
open OpenProblems.QEDE179 QAlgorithms

noncomputable def conv {n : ℕ} : DTree (Fin n × Fin n) Bool →
    DecisionTree {e : Sym2 (Fin n) // ¬ e.IsDiag} Bool Bool
  | .leaf c => .leaf c
  | .node a t₀ t₁ => if h : a.1 = a.2 then conv t₀ else
      .node ⟨s(a.1, a.2), by simpa using h⟩ (fun b => if b = true then conv t₁ else conv t₀)

theorem conv_eval {n : ℕ} (X : Set {e : Sym2 (Fin n) // ¬ e.IsDiag}) (t : DTree (Fin n × Fin n) Bool) :
    (conv t).eval (bits X) = t.eval (adjBits (SimpleGraph.fromEdgeSet (Subtype.val '' X))) := by
  classical
  induction t with
  | leaf c => rfl
  | node a t₀ t₁ h0 h1 =>
    unfold conv
    by_cases h : a.1 = a.2
    · simp [h, DTree.eval, adjBits, h0]
    · simp only [h, dite_false, DecisionTree.eval, DTree.eval]
      by_cases hm : (⟨s(a.1, a.2), by simpa using h⟩ : {e : Sym2 (Fin n) // ¬ e.IsDiag}) ∈ X
      · simp [bits, hm, adjBits, h, h1]
      · simp [bits, hm, adjBits, h, h0]

theorem conv_queries {n : ℕ} (x) (t : DTree (Fin n × Fin n) Bool) :
    (conv t).queries x ≤ t.depth := by
  induction t with
  | leaf c => simp [conv, DecisionTree.queries]
  | node a t₀ t₁ h0 h1 =>
    unfold conv
    by_cases h : a.1 = a.2
    · simp only [h, dite_true, DTree.depth]; omega
    · simp only [h, dite_false, DecisionTree.queries, DTree.depth]
      split <;> omega

theorem graphR_le {n : ℕ} (f : SimpleGraph (Fin n) → Bool) (d : ℕ) (h : RandSolves f d) :
    graphR f ≤ d := by
  classical
  obtain ⟨m, T, w, hw, hsum, hd, hs⟩ := h
  have hone : ∑ i, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hsum, ENNReal.ofReal_one]
  let A : RandDecisionTree {e : Sym2 (Fin n) // ¬ e.IsDiag} Bool Bool :=
    (PMF.ofFintype (fun i => ENNReal.ofReal (w i)) hone).map fun i => conv (T i)
  refine Nat.sInf_le ⟨A, ?_, ?_⟩
  · intro t ht x
    simp only [A, PMF.support_map, Set.mem_image] at ht
    obtain ⟨i, -, rfl⟩ := ht
    exact (conv_queries x _).trans (hd i)
  · intro X
    refine (hs (SimpleGraph.fromEdgeSet (Subtype.val '' X))).trans (le_of_eq ?_)
    unfold successProb
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp, conv_eval, PMF.ofFintype_apply, graphFn]
      by_cases hc : f (SimpleGraph.fromEdgeSet (Subtype.val '' X)) =
          DTree.eval (adjBits (SimpleGraph.fromEdgeSet (Subtype.val '' X))) (T i)
      · simp [hc, ENNReal.toReal_ofReal (hw i)]
      · have hc' := fun h => hc (Eq.symm h)
        simp [hc]; intro hh; exact (hc hh.symm).elim
    · intro i _; split_ifs <;> simp

/-- Theorem 1 implies the published QED-E179 claim. -/
theorem qed_e179 : Claim := by
  obtain ⟨c, hc, h⟩ := theorem_1
  refine ⟨1 / 6, by norm_num, c, hc, fun n f hp hm hn d hd => ?_⟩
  have h1 := h n f (fun G H ⟨e⟩ => hp e.toEquiv H G (fun i j => e.map_adj_iff.symm)) (Or.inl fun G H hGH => ?_)
    ⟨⟨⊤, hn.2⟩, ⟨⊥, hn.1⟩⟩
  · have : (4 : ℝ) / 3 + 1 / 6 = 3 / 2 := by norm_num
    rw [this]
    exact h1.trans (by exact_mod_cast graphR_le f d hd)
  · cases hg : f G
    · simp
    · simp [hm G H hGH hg]
end RandAKR

theorem solution : OpenProblems.QEDE179.Claim := RandAKR.qed_e179
