-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.dirichlet_quadratic_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:57:09.398238+00:00
-- url     : https://prove2.me/submissions/3c17612f-7db5-4f88-8daa-b07bbe505856

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964
import Theorems.hex_39.hex_00.Thm_SpatialZ2GibbsBridgeV2_mul_pair_swap
import Theorems.hex_e3.hex_68.Thm_SpatialZ2GibbsBridgeV2_sq_nonneg
import Theorems.hex_35.hex_21.Thm_SpatialZ2GibbsBridgeV2_sumRange_add
import Theorems.hex_62.hex_88.Thm_SpatialZ2GibbsBridgeV2_sumRange_congr
import Theorems.hex_2f.hex_a3.Thm_SpatialZ2GibbsBridgeV2_sumRange_le
import Theorems.hex_5f.hex_27.Thm_SpatialZ2GibbsBridgeV2_sumRange_mul_left
import Theorems.hex_91.hex_bd.Thm_SpatialZ2GibbsBridgeV2_sumRange_mul_right
import Theorems.hex_b3.hex_4c.Thm_SpatialZ2GibbsBridgeV2_sumRange_nonneg
import Theorems.hex_3c.hex_11.Thm_SpatialZ2GibbsBridgeV2_sumRange_sub
import Theorems.hex_0e.hex_29.Thm_SpatialZ2GibbsBridgeV2_sumRange_swap

open SpatialZ2GibbsBridgeV2

theorem solution (d : Nat) (M : Nat → Nat → Int)
    (hSym : ∀ i j, M i j = M j i) (hNonneg : ∀ i j, i < d → j < d → 0 ≤ M i j)
    (om v : Nat → Int) (R : Int) (hOmPos : ∀ i, i < d → 0 ≤ om i)
    (hRow : ∀ i, i < d → matVec d M om i ≤ R * om i) :
    dot d (fun i => om i * v i) (matVec d M (fun j => om j * v j)) ≤
      R * normSq d (fun i => om i * v i) := by
  -- Expand `sum_i sum_j M i j * om i * om j * (v i - v j)^2 >= 0`
  have hSq : 0 ≤ sumRange d (fun i => sumRange d (fun j =>
      M i j * om i * om j * ((v i - v j) * (v i - v j)))) := by
    apply sumRange_nonneg; intro i hi
    apply sumRange_nonneg; intro j hj
    have hm := hNonneg i j hi hj
    have ho1 := hOmPos i hi
    have ho2 := hOmPos j hj
    have hmo := Int.mul_nonneg (Int.mul_nonneg hm ho1) ho2
    exact Int.mul_nonneg hmo (sq_nonneg (v i - v j))
  have hId : sumRange d (fun i => sumRange d (fun j =>
      M i j * om i * om j * ((v i - v j) * (v i - v j)))) =
      2 * (sumRange d (fun i => om i * matVec d M om i * (v i * v i)) -
           dot d (fun i => om i * v i) (matVec d M (fun j => om j * v j))) := by
    have hTerm : ∀ i j,
        M i j * om i * om j * ((v i - v j) * (v i - v j)) =
        (om i * (M i j * om j) * (v i * v i) + om j * (M i j * om i) * (v j * v j)) -
        2 * ((om i * v i) * (M i j * (om j * v j))) := by
      intro i j
      have hv : (v i - v j) * (v i - v j) = v i * v i + v j * v j - 2 * (v i * v j) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hc : v i * v j = v j * v i := Int.mul_comm _ _
        omega
      rw [hv, Int.mul_sub, Int.mul_add]
      let W := M i j * om i * om j
      have ha : W * (v i * v i) = om i * (M i j * om j) * (v i * v i) := by
        congr 1; show M i j * om i * om j = om i * (M i j * om j)
        rw [Int.mul_comm (M i j) (om i), Int.mul_assoc (om i) (M i j) (om j)]
      have hb : W * (v j * v j) = om j * (M i j * om i) * (v j * v j) := by
        congr 1; exact Int.mul_comm (M i j * om i) (om j)
      have hc : W * (2 * (v i * v j)) = 2 * ((om i * v i) * (M i j * (om j * v j))) := by
        calc
          (M i j * om i * om j) * (2 * (v i * v j))
              = 2 * ((M i j * om i * om j) * (v i * v j)) := by
                rw [Int.mul_comm _ (2 * (v i * v j)), Int.mul_assoc 2 (v i * v j) _,
                    Int.mul_comm (v i * v j) _]
          _ = 2 * ((om i * v i) * (M i j * (om j * v j))) := by
                congr 1
                rw [Int.mul_comm (M i j) (om i), Int.mul_assoc (om i) (M i j) (om j),
                    mul_pair_swap (om i) (M i j * om j) (v i) (v j)]
                congr 1
                exact Int.mul_assoc (M i j) (om j) (v j)
      rw [ha, hb, hc]
    calc
      sumRange d (fun i => sumRange d (fun j => M i j * om i * om j * ((v i - v j) * (v i - v j))))
          = sumRange d (fun i => sumRange d (fun j =>
              (om i * (M i j * om j) * (v i * v i) + om j * (M i j * om i) * (v j * v j)) -
              2 * ((om i * v i) * (M i j * (om j * v j))))) := by
            apply sumRange_congr; intro i _; apply sumRange_congr; intro j _; exact hTerm i j
      _ = (sumRange d (fun i => sumRange d (fun j => om i * (M i j * om j) * (v i * v i))) +
           sumRange d (fun i => sumRange d (fun j => om j * (M i j * om i) * (v j * v j)))) -
          sumRange d (fun i => sumRange d (fun j => 2 * ((om i * v i) * (M i j * (om j * v j))))) := by
            rw [← sumRange_add, ← sumRange_sub]
            apply sumRange_congr; intro i _
            rw [sumRange_sub, sumRange_add]
      _ = 2 * sumRange d (fun i => om i * matVec d M om i * (v i * v i)) -
          2 * dot d (fun i => om i * v i) (matVec d M (fun j => om j * v j)) := by
            have s1 : sumRange d (fun i => sumRange d (fun j => om i * (M i j * om j) * (v i * v i))) =
                sumRange d (fun i => om i * matVec d M om i * (v i * v i)) := by
              apply sumRange_congr; intro i _
              rw [sumRange_mul_right, sumRange_mul_left]; rfl
            have s2 : sumRange d (fun i => sumRange d (fun j => om j * (M i j * om i) * (v j * v j))) =
                sumRange d (fun j => om j * matVec d M om j * (v j * v j)) := by
              rw [sumRange_swap]
              apply sumRange_congr; intro j _
              rw [sumRange_mul_right, sumRange_mul_left]
              congr 1; congr 1
              apply sumRange_congr; intro i _
              rw [hSym i j]
            have s3 : sumRange d (fun i => sumRange d (fun j => 2 * ((om i * v i) * (M i j * (om j * v j))))) =
                2 * dot d (fun i => om i * v i) (matVec d M (fun j => om j * v j)) := by
              rw [sumRange_congr (fun i _ => sumRange_mul_left d 2 _), sumRange_mul_left]
              congr 1
              apply sumRange_congr; intro i _
              rw [sumRange_mul_left]
              rfl
            rw [s1, s2, s3]
            omega
      _ = 2 * (sumRange d (fun i => om i * matVec d M om i * (v i * v i)) -
               dot d (fun i => om i * v i) (matVec d M (fun j => om j * v j))) := by
            rw [Int.mul_sub]
  rw [hId] at hSq
  have hQuad : dot d (fun i => om i * v i) (matVec d M (fun j => om j * v j)) ≤
      sumRange d (fun i => om i * matVec d M om i * (v i * v i)) := by omega
  have hRowSum : sumRange d (fun i => om i * matVec d M om i * (v i * v i)) ≤
      R * normSq d (fun i => om i * v i) := by
    simp only [normSq, dot]
    rw [← sumRange_mul_left]
    apply sumRange_le
    intro i hi
    have hr := hRow i hi
    have hvi : 0 ≤ v i * v i := sq_nonneg (v i)
    have hoi : 0 ≤ om i := hOmPos i hi
    have hmul : om i * matVec d M om i ≤ om i * (R * om i) := Int.mul_le_mul_of_nonneg_left hr hoi
    have hmul2 : om i * matVec d M om i * (v i * v i) ≤ om i * (R * om i) * (v i * v i) :=
      Int.mul_le_mul_of_nonneg_right hmul hvi
    have hrhs : om i * (R * om i) * (v i * v i) = R * ((om i * v i) * (om i * v i)) := by
      rw [Int.mul_comm (om i) (R * om i), Int.mul_assoc R (om i) (om i), Int.mul_assoc R (om i * om i) (v i * v i),
          mul_pair_swap (om i) (om i) (v i) (v i)]
    omega
  exact Int.le_trans hQuad hRowSum
