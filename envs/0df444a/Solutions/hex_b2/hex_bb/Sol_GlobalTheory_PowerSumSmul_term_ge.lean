-- Prove2me | solution 1 for GlobalTheory.PowerSumSmul.term_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:45:42.302912+00:00
-- url     : https://prove2.me/submissions/016adce3-81ec-477c-b19b-e92174da64dc

import Mathlib
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
import Theorems.hex_e6.hex_c0.Thm_GlobalTheory_PowerSumSmul_abel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.PowerSumSmul
variable {ι : Type} [Fintype ι] {N : ℕ}
namespace GlobalTheory.PowerSumSmul
theorem _root_.solution (j : ℕ) (hj1 : 1 ≤ j) (hjN : j < N) (w r : Fin N → ℝ) (P : ℝ)
    (hdom : ∀ a b : Fin N, a ≤ b → w b ≤ w a)
    (hs : ∀ m, 1 ≤ m → m < N → ∑ k ∈ range m, ext r k ≤ P) (h0 : ∑ k ∈ range N, ext r k = 0) :
    P * (ext w (N - 1) - ext w 0) + (ext w (j - 1) - ext w j) * (P - ∑ k ∈ range j, ext r k) ≤
      ∑ i, -(w i) * r i := by
  rw [abel w r h0]
  have hmono : ∀ i ∈ range (N - 1), ext w (i + 1) - ext w i ≤ 0 := fun i hi => by
    rw [mem_range] at hi
    have h1 : i + 1 < N := by omega
    have h2 : i < N := by omega
    simp only [ext, h1, h2, dif_pos]
    have := hdom ⟨i, h2⟩ ⟨i + 1, h1⟩ (by simp [Fin.le_iff_val_le_val])
    linarith
  have hsplit : ∀ i ∈ range (N - 1), (ext w (i + 1) - ext w i) * ∑ k ∈ range (i + 1), ext r k =
      P * (ext w (i + 1) - ext w i) + (ext w (i + 1) - ext w i) * (∑ k ∈ range (i + 1), ext r k - P) :=
    fun i _ => by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub]
  have hN1 : N - 1 = (N - 1 - 1) + 1 := by omega
  have hj' : j - 1 ∈ range (N - 1) := by rw [mem_range]; omega
  have hnn : ∀ i ∈ range (N - 1), 0 ≤ (ext w (i + 1) - ext w i) * (∑ k ∈ range (i + 1), ext r k - P) :=
    fun i hi => by
      have h1 := hmono i hi
      have h2 := hs (i + 1) (by omega) (by rw [mem_range] at hi; omega)
      nlinarith
  have hsingle := Finset.single_le_sum hnn hj'
  have hj2 : j - 1 + 1 = j := by omega
  rw [hj2] at hsingle
  nlinarith
end GlobalTheory.PowerSumSmul
