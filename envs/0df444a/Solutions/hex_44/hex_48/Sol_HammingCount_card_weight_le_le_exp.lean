-- Prove2me | solution 1 for HammingCount.card_weight_le_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:34:56.861137+00:00
-- url     : https://prove2.me/submissions/d6781482-3bb3-4b59-a197-023c96b8a1ed

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Theorems.hex_aa.hex_d6.Thm_BinomialEntropy_sum_choose_le_exp_binEntropy

open QAlgorithms Finset

theorem card_weight_eq_aux (n k : ℕ) :
    ((Finset.univ : Finset (Qubits n)).filter fun x => hammingWeight x = k).card
      = n.choose k := by
  classical
  have hbij : ((Finset.univ : Finset (Qubits n)).filter fun x => hammingWeight x = k).card
      = (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun x _ => Finset.univ.filter fun i => x i = true) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hx⟩
    · intro x hx y hy h
      funext i
      have hi : (i ∈ Finset.univ.filter fun j => x j = true)
          ↔ (i ∈ Finset.univ.filter fun j => y j = true) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Bool.eq_iff_iff.mpr hi
    · intro s hs
      simp only [Finset.mem_powersetCard] at hs
      refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have : (Finset.univ.filter fun i => (decide (i ∈ s)) = true) = s := by ext i; simp
        rw [hammingWeight, this, hs.2]
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_weight_le_eq_sum_aux (n m : ℕ) :
    ((Finset.univ : Finset (Qubits n)).filter fun x => hammingWeight x ≤ m).card
      = ∑ k ∈ Finset.range (m + 1), n.choose k := by
  classical
  have hfib : ((Finset.univ : Finset (Qubits n)).filter fun x => hammingWeight x ≤ m).card
      = ∑ k ∈ Finset.range (m + 1),
          (((Finset.univ : Finset (Qubits n)).filter fun x => hammingWeight x ≤ m).filter
            fun x => hammingWeight x = k).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    exact Finset.mem_range.mpr (by omega)
  rw [hfib]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [Finset.filter_filter]
  have hcollapse : ((Finset.univ : Finset (Qubits n)).filter
      fun x => hammingWeight x ≤ m ∧ hammingWeight x = k)
      = (Finset.univ : Finset (Qubits n)).filter fun x => hammingWeight x = k := by
    refine Finset.filter_congr fun x _ => ?_
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  rw [hcollapse, card_weight_eq_aux]

theorem solution (n m : ℕ) (hm : 2 * m ≤ n) :
    (((Finset.univ : Finset (Qubits n)).filter fun x => hammingWeight x ≤ m).card : ℝ)
      ≤ Real.exp ((n : ℝ) * Real.binEntropy ((m : ℝ) / (n : ℝ))) := by
  rw [card_weight_le_eq_sum_aux]
  push_cast
  exact BinomialEntropy.sum_choose_le_exp_binEntropy n m hm
