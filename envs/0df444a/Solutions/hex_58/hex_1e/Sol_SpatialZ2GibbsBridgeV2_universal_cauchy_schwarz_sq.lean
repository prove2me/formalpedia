-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.universal_cauchy_schwarz_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:56:52.570826+00:00
-- url     : https://prove2.me/submissions/8aa7c0cf-11a2-4118-add3-e10560d9c6c0

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964
import Theorems.hex_50.hex_2b.Thm_SpatialZ2GibbsBridgeV2_mul_swap_bc
import Theorems.hex_e3.hex_68.Thm_SpatialZ2GibbsBridgeV2_sq_nonneg
import Theorems.hex_35.hex_21.Thm_SpatialZ2GibbsBridgeV2_sumRange_add
import Theorems.hex_62.hex_88.Thm_SpatialZ2GibbsBridgeV2_sumRange_congr
import Theorems.hex_5f.hex_27.Thm_SpatialZ2GibbsBridgeV2_sumRange_mul_left
import Theorems.hex_91.hex_bd.Thm_SpatialZ2GibbsBridgeV2_sumRange_mul_right
import Theorems.hex_b3.hex_4c.Thm_SpatialZ2GibbsBridgeV2_sumRange_nonneg
import Theorems.hex_3c.hex_11.Thm_SpatialZ2GibbsBridgeV2_sumRange_sub

open SpatialZ2GibbsBridgeV2

theorem solution (d : Nat) (u v : Nat → Int) :
    dot d u v * dot d u v ≤ normSq d u * normSq d v := by
  have hLagrange :
      sumRange d (fun i => sumRange d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
      2 * (normSq d u * normSq d v - dot d u v * dot d u v) := by
    have hTerm : ∀ i j,
        (u i * v j - u j * v i) * (u i * v j - u j * v i) =
        (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i) - 2 * (u i * v i) * (u j * v j) := by
      intro i j
      have h1 : (u i * v j - u j * v i) * (u i * v j - u j * v i) =
          (u i * v j) * (u i * v j) + (u j * v i) * (u j * v i) - 2 * ((u i * v j) * (u j * v i)) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hc : (u i * v j) * (u j * v i) = (u j * v i) * (u i * v j) := Int.mul_comm _ _
        omega
      have ha : (u i * v j) * (u i * v j) = (u i * u i) * (v j * v j) := by
        calc
          (u i * v j) * (u i * v j) = u i * (v j * (u i * v j)) := Int.mul_assoc _ _ _
          _ = u i * ((u i * v j) * v j) := by rw [Int.mul_comm (v j) (u i * v j)]
          _ = u i * (u i * (v j * v j)) := by rw [Int.mul_assoc (u i) (v j) (v j)]
          _ = (u i * u i) * (v j * v j) := (Int.mul_assoc _ _ _).symm
      have hb : (u j * v i) * (u j * v i) = (u j * u j) * (v i * v i) := by
        calc
          (u j * v i) * (u j * v i) = u j * (v i * (u j * v i)) := Int.mul_assoc _ _ _
          _ = u j * ((u j * v i) * v i) := by rw [Int.mul_comm (v i) (u j * v i)]
          _ = u j * (u j * (v i * v i)) := by rw [Int.mul_assoc (u j) (v i) (v i)]
          _ = (u j * u j) * (v i * v i) := (Int.mul_assoc _ _ _).symm
      have hc2 : (u i * v j) * (u j * v i) = (u i * v i) * (u j * v j) := by
        calc
          (u i * v j) * (u j * v i) = u i * (v j * (u j * v i)) := Int.mul_assoc _ _ _
          _ = u i * ((u j * v j) * v i) := by
                rw [Int.mul_comm (v j) (u j * v i), Int.mul_assoc (u j) (v i) (v j), Int.mul_comm (v i) (v j),
                    ← Int.mul_assoc (u j) (v j) (v i)]
          _ = u i * (v i * (u j * v j)) := by rw [Int.mul_comm (u j * v j) (v i)]
          _ = (u i * v i) * (u j * v j) := (Int.mul_assoc _ _ _).symm
      rw [h1, ha, hb, hc2, Int.mul_assoc 2 (u i * v i) (u j * v j)]
    calc
      sumRange d (fun i => sumRange d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i)))
          = sumRange d (fun i => sumRange d (fun j =>
              (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i) - 2 * (u i * v i) * (u j * v j))) := by
            apply sumRange_congr; intro i _; apply sumRange_congr; intro j _; exact hTerm i j
      _ = sumRange d (fun i =>
              sumRange d (fun j => (u i * u i) * (v j * v j)) +
              sumRange d (fun j => (u j * u j) * (v i * v i)) -
              sumRange d (fun j => (2 * (u i * v i)) * (u j * v j))) := by
            apply sumRange_congr; intro i _
            rw [sumRange_sub, sumRange_add]
      _ = sumRange d (fun i => (u i * u i) * normSq d v + normSq d u * (v i * v i) - (2 * (u i * v i)) * dot d u v) := by
            apply sumRange_congr; intro i _
            rw [sumRange_mul_left d (u i * u i) (fun j => v j * v j)]
            rw [sumRange_mul_right d (v i * v i) (fun j => u j * u j)]
            rw [sumRange_mul_left d (2 * (u i * v i)) (fun j => u j * v j)]
            rfl
      _ = sumRange d (fun i => (u i * u i) * normSq d v) +
          sumRange d (fun i => normSq d u * (v i * v i)) -
          sumRange d (fun i => (2 * dot d u v) * (u i * v i)) := by
            rw [sumRange_sub, sumRange_add]
            congr 1
            apply sumRange_congr; intro i _
            exact mul_swap_bc 2 (u i * v i) (dot d u v)
      _ = normSq d u * normSq d v + normSq d u * normSq d v - (2 * dot d u v) * dot d u v := by
            rw [sumRange_mul_right, sumRange_mul_left, sumRange_mul_left]; rfl
      _ = 2 * (normSq d u * normSq d v - dot d u v * dot d u v) := by
            rw [Int.mul_assoc 2 (dot d u v) (dot d u v)]
            omega
  have hNonneg : 0 ≤ sumRange d (fun i => sumRange d (fun j =>
      (u i * v j - u j * v i) * (u i * v j - u j * v i))) := by
    apply sumRange_nonneg; intro i _
    apply sumRange_nonneg; intro j _
    exact sq_nonneg _
  rw [hLagrange] at hNonneg
  omega
