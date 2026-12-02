-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.fact_4_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:56:28.22417+00:00
-- url     : https://prove2.me/submissions/8d69a8f6-1db3-44cf-a753-b7e6835cd4ad

import Mathlib
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Theorems.hex_cd.hex_60.Thm_QuantumCycleColoring_FourColor_lemma_4_2

section
open scoped Kronecker ComplexOrder

namespace QuantumCycleColoring.FourColor

open Matrix

theorem chk_fact_4_8 {d : Type} [Fintype d] [DecidableEq d]
    (P Q : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hPQ : (Q - P).PosSemidef) :
    energy Λ P ≤ energy Λ Q := by
  obtain ⟨K1, M1, h1⟩ := (lemma_4_2 P hP Λ hΛ).2
  obtain ⟨K2, M2, h2⟩ := (lemma_4_2 (Q - P) hPQ Λ hΛ).2
  have hQ' : Q = ∑ k : Fin (K1 + K2), ketBra (vecM ((Fin.append M1 M2 : Fin (K1 + K2) → Matrix d d ℂ) k)) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← h1, ← h2]; abel
  rw [(lemma_4_2 P hP Λ hΛ).1 K1 M1 h1, (lemma_4_2 Q hQ Λ hΛ).1 _ _ hQ']
  set f : Fin (K1 + K2) → Fin (K1 + K2) → ℝ := fun k l =>
    frobNorm (Λ * (Fin.append M1 M2 : Fin (K1 + K2) → Matrix d d ℂ) k * Λ *
      (Fin.append M1 M2 : Fin (K1 + K2) → Matrix d d ℂ) l * Λ) ^ 2 with hf
  have hnn : ∀ k l, 0 ≤ f k l := fun k l => by positivity
  rw [Fin.sum_univ_add]
  have h3 : ∑ k : Fin K1, ∑ l : Fin K1,
      frobNorm (Λ * M1 k * Λ * M1 l * Λ) ^ 2 =
      ∑ k : Fin K1, ∑ l : Fin K1, f (Fin.castAdd K2 k) (Fin.castAdd K2 l) := by
    simp [hf, Fin.append_left]
  rw [h3]
  have h4 : ∑ k : Fin K1, ∑ l : Fin K1, f (Fin.castAdd K2 k) (Fin.castAdd K2 l) ≤
      ∑ k : Fin K1, ∑ l : Fin (K1 + K2), f (Fin.castAdd K2 k) l := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Fin.sum_univ_add (f := fun l => f (Fin.castAdd K2 k) l)]
    have : 0 ≤ ∑ l : Fin K2, f (Fin.castAdd K2 k) (Fin.natAdd K1 l) :=
      Finset.sum_nonneg fun _ _ => hnn _ _
    linarith
  have h5 : 0 ≤ ∑ k : Fin K2, ∑ l : Fin (K1 + K2), f (Fin.natAdd K1 k) l :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _
  linarith

end QuantumCycleColoring.FourColor
end

theorem solution : type_of% @QuantumCycleColoring.FourColor.chk_fact_4_8 := @QuantumCycleColoring.FourColor.chk_fact_4_8
