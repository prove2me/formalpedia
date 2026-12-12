-- Prove2me | solution 1 for ConvexBodyAffineGeometry.ellipsoid_section_projection_kantorovich_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:52:35.089599+00:00
-- url     : https://prove2.me/submissions/82c4a02c-38e9-4965-8b29-ccde21f213bb

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_62.hex_c4.Thm_ConvexBodyAffineGeometry_sq_nonneg

open ConvexBodyAffineGeometry

theorem solution
    (m M P : Int) (hm : 0 < m) (hM : m ≤ M) (hP : 0 < P)
    (modes : List (Int × Int × Int))
    (hmodes : ∀ t ∈ modes, 0 ≤ t.1 ∧ m ≤ t.2.1 ∧ t.2.1 ≤ M ∧ t.2.1 * t.2.2 = P) :
    let W := modes.foldr (fun t acc => t.1 + acc) 0
    let S1 := modes.foldr (fun t acc => t.1 * t.2.1 + acc) 0
    let Sm1 := modes.foldr (fun t acc => t.1 * t.2.2 + acc) 0
    4 * m * M * S1 * Sm1 ≤ P * (m + M) ^ 2 * W ^ 2 := by
  intro W S1 Sm1
  have hnonneg : 0 ≤ W ∧ 0 ≤ S1 ∧ 0 ≤ Sm1 := by
    change 0 ≤ modes.foldr (fun t acc => t.1 + acc) 0
         ∧ 0 ≤ modes.foldr (fun t acc => t.1 * t.2.1 + acc) 0
         ∧ 0 ≤ modes.foldr (fun t acc => t.1 * t.2.2 + acc) 0
    induction modes with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.foldr_cons]
      have hhd := hmodes hd (List.mem_cons_self ..)
      have htl := ih (fun t ht => hmodes t (List.mem_cons_of_mem hd ht))
      have hinv : 0 ≤ hd.2.2 := by
        by_cases hok : 0 ≤ hd.2.2
        · exact hok
        · have hlam : 0 < hd.2.1 := by omega
          have := Int.mul_pos hlam (by omega : 0 < -hd.2.2)
          have : hd.2.1 * (-hd.2.2) = -(hd.2.1 * hd.2.2) := by grind
          omega
      have h1 : 0 ≤ hd.1 * hd.2.1 := Int.mul_nonneg hhd.1 (by omega)
      have h2 : 0 ≤ hd.1 * hd.2.2 := Int.mul_nonneg hhd.1 hinv
      exact ⟨by omega, by omega, by omega⟩
  have hlin : P * S1 + m * M * Sm1 ≤ P * (m + M) * W := by
    clear hnonneg
    change P * (modes.foldr (fun t acc => t.1 * t.2.1 + acc) 0)
         + m * M * (modes.foldr (fun t acc => t.1 * t.2.2 + acc) 0)
         ≤ P * (m + M) * (modes.foldr (fun t acc => t.1 + acc) 0)
    induction modes with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.foldr_cons]
      have hhd := hmodes hd (List.mem_cons_self ..)
      have htl := ih (fun t ht => hmodes t (List.mem_cons_of_mem hd ht))
      have hquad : 0 ≤ (hd.2.1 - m) * (M - hd.2.1) := Int.mul_nonneg (by omega) (by omega)
      have hinv_nonneg : 0 ≤ hd.2.2 := by
        by_cases hok : 0 ≤ hd.2.2
        · exact hok
        · have hlam : 0 < hd.2.1 := by omega
          have := Int.mul_pos hlam (by omega : 0 < -hd.2.2)
          have : hd.2.1 * (-hd.2.2) = -(hd.2.1 * hd.2.2) := by grind
          omega
      have hstep_pt : P * hd.2.1 + m * M * hd.2.2 ≤ P * (m + M) := by
        have hid :
            P * (m + M) - (P * hd.2.1 + m * M * hd.2.2)
              = hd.2.2 * ((hd.2.1 - m) * (M - hd.2.1))
                + (P - hd.2.1 * hd.2.2) * (m + M - hd.2.1) := by
          grind
        rw [hhd.2.2.2] at hid
        have hpos := Int.mul_nonneg hinv_nonneg hquad
        have hzero : (P - P) * (m + M - hd.2.1) = 0 := by grind
        omega
      have hmul := Int.mul_le_mul_of_nonneg_left hstep_pt hhd.1
      have h1 : P * (hd.1 * hd.2.1 + List.foldr (fun t acc => t.1 * t.2.1 + acc) 0 tl)
                  = hd.1 * (P * hd.2.1) + P * List.foldr (fun t acc => t.1 * t.2.1 + acc) 0 tl := by grind
      have h2 : m * M * (hd.1 * hd.2.2 + List.foldr (fun t acc => t.1 * t.2.2 + acc) 0 tl)
                  = hd.1 * (m * M * hd.2.2) + m * M * List.foldr (fun t acc => t.1 * t.2.2 + acc) 0 tl := by grind
      have h3 : P * (m + M) * (hd.1 + List.foldr (fun t acc => t.1 + acc) 0 tl)
                  = hd.1 * (P * (m + M)) + P * (m + M) * List.foldr (fun t acc => t.1 + acc) 0 tl := by grind
      have h4 : hd.1 * (P * hd.2.1 + m * M * hd.2.2) = hd.1 * (P * hd.2.1) + hd.1 * (m * M * hd.2.2) := by grind
      omega
  have hA : 0 ≤ P * S1 := Int.mul_nonneg (by omega) hnonneg.2.1
  have hB : 0 ≤ m * M * Sm1 := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hnonneg.2.2
  have hamgm : 4 * (P * S1) * (m * M * Sm1) ≤ (P * S1 + m * M * Sm1) ^ 2 := by
    have : (P * S1 + m * M * Sm1) ^ 2 - 4 * (P * S1) * (m * M * Sm1) = (P * S1 - m * M * Sm1) ^ 2 := by grind
    have := sq_nonneg (P * S1 - m * M * Sm1)
    omega
  have hsq_le : (P * S1 + m * M * Sm1) ^ 2 ≤ (P * (m + M) * W) ^ 2 := by
    have hsum : 0 ≤ (P * (m + M) * W) + (P * S1 + m * M * Sm1) := by omega
    have hdiff : 0 ≤ (P * (m + M) * W) - (P * S1 + m * M * Sm1) := by omega
    have hid : (P * (m + M) * W) ^ 2 - (P * S1 + m * M * Sm1) ^ 2
                 = ((P * (m + M) * W) - (P * S1 + m * M * Sm1))
                   * ((P * (m + M) * W) + (P * S1 + m * M * Sm1)) := by grind
    have := Int.mul_nonneg hdiff hsum
    omega
  have hPmul : P * (4 * m * M * S1 * Sm1) ≤ P * (P * (m + M) ^ 2 * W ^ 2) := by
    have hL : P * (4 * m * M * S1 * Sm1) = 4 * (P * S1) * (m * M * Sm1) := by grind
    have hR : P * (P * (m + M) ^ 2 * W ^ 2) = (P * (m + M) * W) ^ 2 := by grind
    omega
  by_cases hok : 4 * m * M * S1 * Sm1 ≤ P * (m + M) ^ 2 * W ^ 2
  · exact hok
  · have := Int.mul_pos hP (by omega : 0 < 4 * m * M * S1 * Sm1 - P * (m + M) ^ 2 * W ^ 2)
    have : P * (4 * m * M * S1 * Sm1 - P * (m + M) ^ 2 * W ^ 2)
             = P * (4 * m * M * S1 * Sm1) - P * (P * (m + M) ^ 2 * W ^ 2) := by grind
    omega
