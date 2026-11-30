-- Prove2me | solution 1 for AgnosticTNS.Aux.APP.final_call_and_substitution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:52:28.054791+00:00
-- url     : https://prove2.me/submissions/64077b19-1f8f-4b4b-a9a8-a6a6ed55fe9a

import Mathlib
import Definitions.hex_22.hex_7a.Def_AgnosticTNS_leafBranching

open AgnosticTNS

namespace AgnosticTNS.Aux.APPpf

lemma one_le_leafBranching (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hn : 2 ≤ n) :
    1 ≤ leafBranching T := by
  classical
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  unfold leafBranching
  obtain ⟨ℓ0, hℓ0⟩ := hT.exists_vert_degree_one_of_nontrivial
  apply le_csInf
  · refine ⟨_, ℓ0, ?_, rfl⟩
    convert hℓ0
  · rintro b ⟨ℓ, hℓ, rfl⟩
    have hdeg : T.degree ℓ = 1 := by convert hℓ
    obtain ⟨u, hu, -⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hdeg
    have hd : T.dist ℓ u = T.dist ℓ ℓ + 1 := by
      rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.2 hu]
    calc 1 ≤ (Finset.univ.filter fun w => T.Adj ℓ w ∧ T.dist ℓ w = T.dist ℓ ℓ + 1).card := by
          apply Finset.card_pos.2
          exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu, hd⟩⟩
      _ ≤ _ := by
          convert Finset.le_sup (f := fun v =>
            (Finset.univ.filter fun w => T.Adj v w ∧ T.dist ℓ w = T.dist ℓ v + 1).card)
            (Finset.mem_univ ℓ)

end AgnosticTNS.Aux.APPpf

open AgnosticTNS AgnosticTNS.Aux.APPpf in
theorem solution (n d χ κ : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hd : 1 ≤ d)
    (hχ : 1 ≤ χ) (ε : ℝ) (hε : 0 < ε) :
    (n : ℝ) / (ε ^ 2 / (128 * n)) ^ 2 = 16384 * (n : ℝ) ^ 3 / ε ^ 4 ∧
    d ^ κ ≤ χ * d ^ (κ + 1) ∧
    d ≤ χ * d ^ (1 + leafBranching T * κ) ∧
    (2 ≤ n → 1 ≤ leafBranching T ∧ d ^ κ ≤ χ * d ^ (1 + leafBranching T * κ)) := by
  have key : ∀ a b : ℕ, a ≤ b → d ^ a ≤ χ * d ^ b := fun a b hab =>
    le_trans (Nat.pow_le_pow_right hd hab) (Nat.le_mul_of_pos_left _ hχ)
  refine ⟨?_, key _ _ (by omega), ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      field_simp
      ring
  · simpa using key 1 (1 + leafBranching T * κ) (by omega)
  · intro hn
    have hb := one_le_leafBranching n T hT hn
    refine ⟨hb, key _ _ ?_⟩
    nlinarith
