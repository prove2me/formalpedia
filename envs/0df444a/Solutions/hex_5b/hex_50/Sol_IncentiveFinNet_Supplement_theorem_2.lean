-- Prove2me | solution 1 for IncentiveFinNet.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T00:38:44.090286+00:00
-- url     : https://prove2.me/submissions/f659cb9c-d628-45a2-a8f4-7405016d420c

import Definitions.hex_8b.hex_e0.Def_IncentiveFinNet_NetworkSetting
import Definitions.hex_32.hex_39.Def_IncentiveFinNet_Stable
import Definitions.hex_87.hex_7d.Def_IncentiveFinNet_Supplement_Dominates
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open Matrix
namespace IncentiveFinNet.Supplement

/-- **Theorem 2 (Stable points cannot be dominated)**, Jalan, Chakrabarti, Sarkar,
*Incentive-Aware Models of Financial Networks*, arXiv:2212.06808v3, p.12 (restated in A.5,
p.36): "Suppose a stable point `(W, P)` exists. Then, there is no feasible `(W′, P′)` that
dominates `(W, P)`."

Stated for every network setting and every stable point `(W, P)` (Definition 3); domination is
`Dominates` (p.12). -/
theorem _root_.solution {n : ℕ} (S : NetworkSetting n) (W P : Matrix (Fin n) (Fin n) ℝ)
    (h : Stable S W P) :
    ¬ ∃ W' P' : Matrix (Fin n) (Fin n) ℝ, Feasible S W' P' ∧ Dominates S W' P' W P  := by
  rintro ⟨W', P', _, ⟨_, hf', hle, k, hlt⟩⟩
  obtain ⟨⟨hW, hP, hz⟩, hmax⟩ := h
  have zero : ∀ (X Q : Matrix (Fin n) (Fin n) ℝ), Matrix.transpose X = X → Matrix.transpose Q = -Q → ∑ i, ∑ j, X j i * Q j i = 0 := by
    intro X Q hX hQ
    have x : ∀ i j, X i j = X j i := fun i j => by
      have := congrFun (congrFun hX j) i; simpa [Matrix.transpose_apply] using this
    have q : ∀ i j, Q i j = -Q j i := fun i j => by
      have := congrFun (congrFun hQ j) i; simpa [Matrix.transpose_apply] using this
    have : ∑ i, ∑ j, X j i * Q j i = -∑ i, ∑ j, X j i * Q j i := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [x i j, q i j]; ring
    linarith
  have total : ∀ (X Q : Matrix (Fin n) (Fin n) ℝ), Matrix.transpose X = X → Matrix.transpose Q = -Q →
      ∑ i, S.utility i X Q = ∑ i, ((∑ j, X j i * S.M j i) - S.γ i * ((fun j => X j i) ⬝ᵥ ((S.Sig i).mulVec fun j => X j i))) := by
    intro X Q hX hQ
    have : ∀ i, S.utility i X Q = ((∑ j, X j i * S.M j i) - S.γ i * ((fun j => X j i) ⬝ᵥ ((S.Sig i).mulVec fun j => X j i))) - ∑ j, X j i * Q j i := by
      intro i
      unfold IncentiveFinNet.NetworkSetting.utility
      have e : ∑ j, X j i * (S.M j i - Q j i) = ∑ j, X j i * S.M j i - ∑ j, X j i * Q j i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [e]; ring
    simp only [this, Finset.sum_sub_distrib, zero X Q hX hQ, sub_zero]
  obtain ⟨hW', hP', hz'⟩ := hf'
  have feas : IncentiveFinNet.Feasible S W' P := ⟨hW', hP, fun i k hk => ⟨(hz' i k hk).1, (hz i k hk).2⟩⟩
  have a : ∑ i, S.utility i W' P ≤ ∑ i, S.utility i W P := Finset.sum_le_sum (fun i _ => hmax i W' feas)
  have b : ∑ i, S.utility i W' P = ∑ i, S.utility i W' P' := by
    rw [total W' P hW' hP, total W' P' hW' hP']
  have c : ∑ i, S.utility i W P < ∑ i, S.utility i W' P' :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨k, Finset.mem_univ k, hlt⟩
  linarith


end IncentiveFinNet.Supplement

