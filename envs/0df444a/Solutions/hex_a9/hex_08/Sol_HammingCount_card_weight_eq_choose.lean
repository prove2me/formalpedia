-- Prove2me | solution 1 for HammingCount.card_weight_eq_choose
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:34:13.963858+00:00
-- url     : https://prove2.me/submissions/cd0501c6-5612-4bd2-aa60-8b80568b06da

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

open QAlgorithms Finset

theorem solution (n k : ℕ) :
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

