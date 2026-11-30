-- Prove2me | solution 1 for AgnosticTNS.Aux.T410.ttn_dimension_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:22:55.41631+00:00
-- url     : https://prove2.me/submissions/a7e54646-734e-4110-b518-c1040095c4a9

import Mathlib
import Theorems.hex_59.hex_04.Thm_AgnosticTNS_Aux_LB_leafBranching_succ_le_maxDegree
import Theorems.hex_55.hex_e1.Thm_AgnosticTNS_Aux_A7_path_leafBranching_eq_one
open Classical

namespace AgnosticTNS.Aux.T410pf
open AgnosticTNS

lemma pow_clog_le (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) : d ^ Nat.clog d r ≤ d * r := by
  rcases Nat.eq_zero_or_pos (Nat.clog d r) with h | h
  · rw [h, pow_zero]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  · rcases Nat.lt_or_ge 1 r with hr1 | hr1
    · have h1 := Nat.pow_pred_clog_lt_self (by omega : 1 < d) hr1
      have e : d ^ Nat.clog d r = d * d ^ (Nat.clog d r).pred := by
        rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h]
      rw [e]; exact Nat.mul_le_mul_left d h1.le
    · have : Nat.clog d r = 0 := Nat.clog_of_right_le_one hr1 d
      omega

lemma pow_kappa_le (d r : ℕ) (hd : 2 ≤ d) (hr : 1 ≤ r) : d ^ max 1 (Nat.clog d r) ≤ d * r := by
  rcases Nat.eq_zero_or_pos (Nat.clog d r) with h | h
  · rw [h]; simpa using Nat.le_mul_of_pos_right d hr
  · rw [max_eq_right h]; exact pow_clog_le d r hd hr

lemma core (d χ b κ : ℕ) (hκ : d ^ κ ≤ d * χ) : χ * d ^ (1 + b * κ) ≤ (d * χ) ^ (b + 1) := by
  calc χ * d ^ (1 + b * κ) = χ * d * (d ^ κ) ^ b := by rw [pow_add, pow_one, mul_comm b κ, pow_mul]; ring
    _ ≤ χ * d * (d * χ) ^ b := by gcongr
    _ = (d * χ) ^ (b + 1) := by ring

lemma lb_small (n : ℕ) (T : SimpleGraph (Fin n)) (hn : n ≤ 1) : leafBranching T = 0 := by
  unfold leafBranching
  have : {b | ∃ ℓ, T.degree ℓ = 1 ∧ b = Finset.univ.sup fun v =>
      (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1).card} = ∅ := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ℓ, hℓ, -⟩
    have := T.degree_lt_card_verts ℓ
    simp at this; omega
  convert Nat.sInf_empty

lemma b_bound (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    leafBranching T + 1 ≤ max 2 T.maxDegree := by
  rcases Nat.lt_or_ge n 2 with h | h
  · rw [lb_small n T (by omega)]; omega
  · rcases Nat.lt_or_ge n 3 with h3 | h3
    · have hdeg : ∀ v, T.degree v ≤ 2 := fun v => by
        have := T.degree_lt_card_verts v; simp at this; omega
      rw [AgnosticTNS.Aux.A7.path_leafBranching_eq_one n T h hT hdeg]; omega
    · exact (AgnosticTNS.Aux.LB.leafBranching_succ_le_maxDegree n T h3 hT).trans (le_max_right _ _)

end AgnosticTNS.Aux.T410pf

open AgnosticTNS AgnosticTNS.Aux.T410pf in
theorem solution (n d χ : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hd : 2 ≤ d) (hχ : 1 ≤ χ) :
    χ * d ^ (max 1 (Nat.clog d χ) + 1) ≤ d ^ 2 * χ ^ 2 ∧
    χ * d ^ (1 + leafBranching T * max 1 (Nat.clog d χ)) ≤ (d * χ) ^ max 2 T.maxDegree ∧
    (3 ≤ n → χ * d ^ (1 + leafBranching T * max 1 (Nat.clog d χ)) ≤ (d * χ) ^ T.maxDegree) := by
  have hκ := pow_kappa_le d χ hd hχ
  have hdχ : 1 ≤ d * χ := Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨?_, ?_, fun h3 => ?_⟩
  · calc χ * d ^ (max 1 (Nat.clog d χ) + 1) = χ * (d ^ max 1 (Nat.clog d χ) * d) := by rw [pow_succ]
      _ ≤ χ * (d * χ * d) := by gcongr
      _ = d ^ 2 * χ ^ 2 := by ring
  · exact (core d χ _ _ hκ).trans (Nat.pow_le_pow_right hdχ (b_bound n T hT))
  · exact (core d χ _ _ hκ).trans
      (Nat.pow_le_pow_right hdχ (AgnosticTNS.Aux.LB.leafBranching_succ_le_maxDegree n T h3 hT))
