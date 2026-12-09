-- Prove2me | solution 1 for CriticalSparseQ2.lemma_2_1_parseval_to_involution
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:31:59.0279+00:00
-- url     : https://prove2.me/submissions/2797d91a-c29b-478b-b1da-c4e3e648d6e8

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Theorems.hex_f3.hex_87.Thm_CriticalSparseQ2_intSum_add
import Theorems.hex_ea.hex_d2.Thm_CriticalSparseQ2_intSum_congr
import Theorems.hex_86.hex_1e.Thm_CriticalSparseQ2_intSum_mul_left
import Theorems.hex_1d.hex_f4.Thm_CriticalSparseQ2_intSum_mul_right
import Theorems.hex_52.hex_c6.Thm_CriticalSparseQ2_intSum_single
import Theorems.hex_3f.hex_8e.Thm_CriticalSparseQ2_intSum_sub
import Theorems.hex_5e.hex_d1.Thm_CriticalSparseQ2_intSum_swap
import Theorems.hex_56.hex_ff.Thm_CriticalSparseQ2_int_mul4_swap

open CriticalSparseQ2

theorem solution (n d : Nat) (S : Int) (U : Nat → Nat → Int)
    (hParseval : ∀ a b, a < d → b < d → colDot n U a b = S * delta a b)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    intSum n (fun t => scaledInv d S U i t * scaledInv d S U t j) = S * S * delta i j := by
  -- First compute ∑_t rowDot(i, t) * rowDot(t, j) = S * rowDot(i, j)
  have hP2 : intSum n (fun t => rowDot d U i t * rowDot d U t j) = S * rowDot d U i j := by
    have h1 : intSum n (fun t => rowDot d U i t * rowDot d U t j) =
              intSum n (fun t => intSum d (fun a => intSum d (fun b => (U i a * U j b) * (U t a * U t b)))) := by
      apply intSum_congr n
      intro t _
      unfold rowDot
      rw [← intSum_mul_right d]
      apply intSum_congr d
      intro a _
      rw [← intSum_mul_left d]
      apply intSum_congr d
      intro b _
      rw [int_mul4_swap (U i a) (U t a) (U t b) (U j b), Int.mul_comm (U t a) (U t b)]
    rw [h1, intSum_swap n d]
    have h2 : intSum d (fun a => intSum n (fun t => intSum d (fun b => (U i a * U j b) * (U t a * U t b)))) =
              intSum d (fun a => S * (U i a * U j a)) := by
      apply intSum_congr d
      intro a ha
      rw [intSum_swap n d]
      have h3 : intSum d (fun b => intSum n (fun t => (U i a * U j b) * (U t a * U t b))) =
                intSum d (fun b => (U i a * U j b) * (S * delta a b)) := by
        apply intSum_congr d
        intro b hb
        rw [intSum_mul_left n]
        exact congrArg (fun z => (U i a * U j b) * z) (hParseval a b ha hb)
      rw [h3]
      have h4 := intSum_single d a (fun b => (U i a * U j b) * (S * delta a b)) ha (fun b _ hne => by
        have hne' : a ≠ b := Ne.symm hne
        simp [delta, hne'])
      rw [h4]
      simp [delta]
      exact Int.mul_comm _ _
    rw [h2, intSum_mul_left d]
    rfl
  -- Expand Q_{it} Q_{tj} = 4 P_{it} P_{tj} - 2 S delta_{it} P_{tj} - 2 S P_{it} delta_{tj} + S^2 delta_{it} delta_{tj}
  have hexp : intSum n (fun t => scaledInv d S U i t * scaledInv d S U t j) =
      intSum n (fun t => 4 * (rowDot d U i t * rowDot d U t j)
        - 2 * S * (delta i t * rowDot d U t j)
        - 2 * S * (rowDot d U i t * delta t j)
        + S * S * (delta i t * delta t j)) := by
    apply intSum_congr n
    intro t _
    unfold scaledInv
    have hmul : (2 * rowDot d U i t - S * delta i t) * (2 * rowDot d U t j - S * delta t j) =
        4 * (rowDot d U i t * rowDot d U t j)
        - 2 * S * (delta i t * rowDot d U t j)
        - 2 * S * (rowDot d U i t * delta t j)
        + S * S * (delta i t * delta t j) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : 2 * rowDot d U i t * (2 * rowDot d U t j) = 4 * (rowDot d U i t * rowDot d U t j) := by
        have : 2 * rowDot d U i t * (2 * rowDot d U t j) = (2 * 2) * (rowDot d U i t * rowDot d U t j) := by
          rw [Int.mul_assoc 2, ← Int.mul_assoc (rowDot d U i t), Int.mul_comm (rowDot d U i t) 2,
              Int.mul_assoc 2, ← Int.mul_assoc 2]
        exact this
      have e2 : 2 * rowDot d U i t * (S * delta t j) = 2 * S * (rowDot d U i t * delta t j) := by
        rw [Int.mul_assoc 2, ← Int.mul_assoc (rowDot d U i t), Int.mul_comm (rowDot d U i t) S,
            Int.mul_assoc S, ← Int.mul_assoc 2]
      have e3 : S * delta i t * (2 * rowDot d U t j) = 2 * S * (delta i t * rowDot d U t j) := by
        rw [Int.mul_assoc S, ← Int.mul_assoc (delta i t), Int.mul_comm (delta i t) 2,
            Int.mul_assoc 2, ← Int.mul_assoc S, Int.mul_comm S 2]
      have e4 : S * delta i t * (S * delta t j) = S * S * (delta i t * delta t j) := by
        rw [Int.mul_assoc S, ← Int.mul_assoc (delta i t), Int.mul_comm (delta i t) S,
            Int.mul_assoc S, ← Int.mul_assoc S]
      rw [e1, e2, e3, e4]
      omega
    exact hmul
  rw [hexp, intSum_add, intSum_sub, intSum_sub]
  rw [intSum_mul_left n 4, intSum_mul_left n (2 * S), intSum_mul_left n (2 * S), intSum_mul_left n (S * S)]
  have hD1 : intSum n (fun t => delta i t * rowDot d U t j) = rowDot d U i j := by
    rw [intSum_single n i _ hi (fun t _ hne => by simp [delta, Ne.symm hne])]
    simp [delta]
  have hD2 : intSum n (fun t => rowDot d U i t * delta t j) = rowDot d U i j := by
    rw [intSum_single n j _ hj (fun t _ hne => by simp [delta, hne])]
    simp [delta]
  have hD3 : intSum n (fun t => delta i t * delta t j) = delta i j := by
    rw [intSum_single n i _ hi (fun t _ hne => by simp [delta, Ne.symm hne])]
    simp [delta]
  rw [hP2, hD1, hD2, hD3]
  have hc1 : 4 * (S * rowDot d U i j) = 2 * S * rowDot d U i j + 2 * S * rowDot d U i j := by
    rw [Int.mul_assoc 2 S (rowDot d U i j)]
    omega
  omega
