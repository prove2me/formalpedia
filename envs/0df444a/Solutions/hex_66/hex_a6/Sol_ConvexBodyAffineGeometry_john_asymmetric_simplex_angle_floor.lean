-- Prove2me | solution 1 for ConvexBodyAffineGeometry.john_asymmetric_simplex_angle_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:45:31.008835+00:00
-- url     : https://prove2.me/submissions/b796c003-8179-4b80-b4c6-7a515a4b1712

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_df.hex_64.Thm_ConvexBodyAffineGeometry_list_cauchy_schwarz

open ConvexBodyAffineGeometry

theorem solution
    (cs : List Int) (gN gD : Int)
    (hgD : 0 < gD) (hS2 : 0 < sumSqL cs)
    (hden : 0 < (sumL cs) ^ 2 - sumSqL cs)
    (hbal : gD * sumSqL cs + gN * ((sumL cs) ^ 2 - sumSqL cs) ≤ 0) :
    let d := sumL cs
    let S2 := sumSqL cs
    let m : Int := (cs.length : Int)
    d ^ 2 - S2 ≤ (m - 1) * S2 ∧
    gN * (d ^ 2 - S2) ≤ -(gD * S2) ∧
    gN * (m - 1) ≤ -gD := by
  intro d S2 m
  have hCS : d ^ 2 ≤ m * S2 := list_cauchy_schwarz cs
  have hS2' : 0 < S2 := hS2
  have hden' : 0 < d ^ 2 - S2 := hden
  have hbal' : gD * S2 + gN * (d ^ 2 - S2) ≤ 0 := hbal
  have hstep1 : d ^ 2 - S2 ≤ (m - 1) * S2 := by
    have : (m - 1) * S2 - (d ^ 2 - S2) = m * S2 - d ^ 2 := by grind
    omega
  have hstep2 : gN * (d ^ 2 - S2) ≤ -(gD * S2) := by omega
  have hgN_neg : gN < 0 := by
    by_cases h0 : gN < 0
    · exact h0
    · have h1 : 0 ≤ gN * (d ^ 2 - S2) := Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 < gD * S2 := Int.mul_pos hgD hS2'
      omega
  have hmul : (-gN) * (d ^ 2 - S2) ≤ (-gN) * ((m - 1) * S2) :=
    Int.mul_le_mul_of_nonneg_left hstep1 (by omega)
  have hS2_ineq : gD * S2 ≤ (-gN) * (m - 1) * S2 := by
    have h1 : (-gN) * (d ^ 2 - S2) = -(gN * (d ^ 2 - S2)) := by grind
    have h2 : (-gN) * ((m - 1) * S2) = (-gN) * (m - 1) * S2 := by grind
    omega
  have hrankin : gN * (m - 1) ≤ -gD := by
    by_cases hok : gN * (m - 1) ≤ -gD
    · exact hok
    · have hpos : 0 < (gD + gN * (m - 1)) * S2 := Int.mul_pos (by omega) hS2'
      have hrew : (gD + gN * (m - 1)) * S2 = gD * S2 - (-gN) * (m - 1) * S2 := by grind
      omega
  exact ⟨hstep1, hstep2, hrankin⟩
