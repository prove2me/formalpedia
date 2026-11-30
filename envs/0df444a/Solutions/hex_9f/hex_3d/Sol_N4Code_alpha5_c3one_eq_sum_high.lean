-- Prove2me | solution 1 for N4Code.alpha5_c3one_eq_sum_high
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:35.60083+00:00
-- url     : https://prove2.me/submissions/cf1d7ee8-0419-4a6a-b850-1cd89fb1577b

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_bd.hex_9d.Thm_N4Code_Y5_iff_weights_c3one
import Theorems.hex_32.hex_d6.Thm_N4Code_Y5_dist_c3one
import Theorems.hex_02.hex_23.Thm_N4Code_alpha5_c3one_eq_sum_aux
import Theorems.hex_f4.hex_e2.Thm_N4Code_Y5WeightCond_c3one_high_iff

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 1)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (hodd1 : Odd (count C 1)) :
    alpha5 C t (n / 2 - 1) =
      ∑ w1 ∈ Finset.Icc 1 (count C 1),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if Y5HighCondC3one C w1 w5 w6 then
              Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) w5 *
                Nat.choose (count C 6) w6
            else 0 := by
  have hdist : ∀ y : Word n, Y5 C t y → (dCode C y = n / 2 - 1 ↔ w_i C 3 y = 1) := by
    intro y hy
    have hd := (Y5_dist_c3one C t y htypes hcol h3 hpar36 hpar53 htotal hy).1
    have hn2 : 2 ≤ n := by
      rcases hodd1 with ⟨k1, hk1⟩
      have hodd3 : Odd (count C 3) := by rw [h3]; exact ⟨0, rfl⟩
      have hodd5 : Odd (count C 5) := by
        rw [← Nat.not_even_iff_odd]
        intro he5
        have hodd3' : ¬ Even (count C 3) := (Nat.not_even_iff_odd.mpr hodd3)
        exact hodd3' (hpar53.mp he5)
      have hodd6 : Odd (count C 6) := by
        rw [← Nat.not_even_iff_odd]
        intro he6
        have hodd3' : ¬ Even (count C 3) := (Nat.not_even_iff_odd.mpr hodd3)
        exact hodd3' (hpar36.mpr he6)
      rcases hodd5 with ⟨k5, hk5⟩
      rcases hodd6 with ⟨k6, hk6⟩
      have h4 : count C 1 + count C 3 + count C 5 + count C 6 = n := by
        calc
          count C 1 + count C 3 + count C 5 + count C 6
              = ∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), count C i := by
                simp [Finset.sum_insert]
                omega
          _ = n := htotal
      rw [h3, hk1, hk5, hk6] at h4
      omega
    have hn2div : 1 ≤ n / 2 := by omega
    constructor
    · intro h
      omega
    · intro h
      omega
  have hcond : ∀ y : Word n, Y5 C t y → w_i C 3 y = 1 →
      Y5WeightCondC3one C 1 (w_i C 1 y) (w_i C 5 y) (w_i C 6 y) := by
    intro y hy hw3
    have hc := (Y5_iff_weights_c3one C t y htypes hcol h3 hpar36 hpar53).1 hy
    simpa [hw3] using hc.2
  have hcond' : ∀ y : Word n, y t = true → w_i C 3 y = 1 →
      Y5WeightCondC3one C 1 (w_i C 1 y) (w_i C 5 y) (w_i C 6 y) → Y5 C t y := by
    intro y hyt hw3 hc
    exact (Y5_iff_weights_c3one C t y htypes hcol h3 hpar36 hpar53).2 ⟨hyt, by simpa [hw3] using hc⟩
  rw [alpha5_c3one_eq_sum_aux C t (n / 2 - 1) 1 htypes hcol h3 hpar36 hpar53 htotal hdist hcond hcond']
  apply Finset.sum_congr rfl
  intro w1 hw1
  apply Finset.sum_congr rfl
  intro w5 hw5
  apply Finset.sum_congr rfl
  intro w6 hw6
  by_cases hc : Y5HighCondC3one C w1 w5 w6
  · rw [if_pos hc, if_pos ((Y5WeightCond_c3one_high_iff C w1 w5 w6).2 hc)]
  · rw [if_neg hc, if_neg]
    intro h
    exact hc ((Y5WeightCond_c3one_high_iff C w1 w5 w6).1 h)
end N4Code
