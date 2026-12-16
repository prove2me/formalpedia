-- Prove2me | solution 1 for Chemotaxis.Paper1.matched_fourPoint_quotient_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:46:02.609846+00:00
-- url     : https://prove2.me/submissions/0ad98dcf-9e3c-4569-a7ab-068545a949d0

import Mathlib

set_option maxSynthPendingDepth 3

open Filter MeasureTheory Set

theorem solution
    {f f' : ℝ → ℝ} {M L K DU h a2 b2 a1 b1 : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hK : 0 ≤ K) (hDU : 0 ≤ DU)
    (hh : h ≠ 0)
    (ha2 : a2 ∈ Set.Icc (0 : ℝ) M)
    (hb2 : b2 ∈ Set.Icc (0 : ℝ) M)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) M)
    (hb1 : b1 ∈ Set.Icc (0 : ℝ) M)
    (hder : ∀ z ∈ Set.Icc (0 : ℝ) M, HasDerivAt f (f' z) z)
    (hder_bound : ∀ z ∈ Set.Icc (0 : ℝ) M, |f' z| ≤ L)
    (hder_lip : ∀ z ∈ Set.Icc (0 : ℝ) M,
      ∀ w ∈ Set.Icc (0 : ℝ) M,
        |f' z - f' w| ≤ K * |z - w|)
    (hbase_quot : |(b2 - b1) / h| ≤ DU) :
    |((f a2 - f b2) - (f a1 - f b1)) / h| ≤
      (L + K * M) * |((a2 - b2) - (a1 - b1)) / h| +
        K * DU * |a1 - b1| := by
  have _ := hM
  have _ := hL
  have _ := hDU
  let da : ℝ := a2 - a1
  let db : ℝ := b2 - b1
  let dd : ℝ := (a2 - b2) - (a1 - b1)
  let A : ℝ → ℝ := fun theta => a1 + theta * da
  let B : ℝ → ℝ := fun theta => b1 + theta * db
  let phi : ℝ → ℝ := fun theta => f (A theta) - f (B theta)
  have hda : da = dd + db := by
    dsimp [da, dd, db]
    ring
  have hA_mem : ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      A theta ∈ Set.Icc (0 : ℝ) M := by
    intro theta htheta
    dsimp [A, da]
    have htheta' : 0 ≤ 1 - theta := sub_nonneg.mpr htheta.2
    rw [show a1 + theta * (a2 - a1) =
        (1 - theta) * a1 + theta * a2 by ring]
    constructor
    · exact add_nonneg (mul_nonneg htheta' ha1.1)
        (mul_nonneg htheta.1 ha2.1)
    · calc
        (1 - theta) * a1 + theta * a2 ≤
            (1 - theta) * M + theta * M :=
          add_le_add
            (mul_le_mul_of_nonneg_left ha1.2 htheta')
            (mul_le_mul_of_nonneg_left ha2.2 htheta.1)
        _ = M := by ring
  have hB_mem : ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      B theta ∈ Set.Icc (0 : ℝ) M := by
    intro theta htheta
    dsimp [B, db]
    have htheta' : 0 ≤ 1 - theta := sub_nonneg.mpr htheta.2
    rw [show b1 + theta * (b2 - b1) =
        (1 - theta) * b1 + theta * b2 by ring]
    constructor
    · exact add_nonneg (mul_nonneg htheta' hb1.1)
        (mul_nonneg htheta.1 hb2.1)
    · calc
        (1 - theta) * b1 + theta * b2 ≤
            (1 - theta) * M + theta * M :=
          add_le_add
            (mul_le_mul_of_nonneg_left hb1.2 htheta')
            (mul_le_mul_of_nonneg_left hb2.2 htheta.1)
        _ = M := by ring
  have hA_sub_B : ∀ theta,
      A theta - B theta = (a1 - b1) + theta * dd := by
    intro theta
    dsimp [A, B]
    rw [hda]
    ring
  have hdb_abs : |db| ≤ M := by
    dsimp [db]
    rw [abs_le]
    constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
  have hphi_der : ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt phi
        (f' (A theta) * da - f' (B theta) * db)
        (Set.Icc (0 : ℝ) 1) theta := by
    intro theta htheta
    have hAder : HasDerivAt A da theta := by
      dsimp [A]
      refine ((hasDerivAt_const theta a1).add
        ((hasDerivAt_id theta).mul_const da)).congr_deriv ?_
      ring
    have hBder : HasDerivAt B db theta := by
      dsimp [B]
      refine ((hasDerivAt_const theta b1).add
        ((hasDerivAt_id theta).mul_const db)).congr_deriv ?_
      ring
    have hfA := (hder (A theta) (hA_mem theta htheta)).comp theta hAder
    have hfB := (hder (B theta) (hB_mem theta htheta)).comp theta hBder
    exact (hfA.sub hfB).hasDerivWithinAt
  have hphi_bound : ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      ‖f' (A theta) * da - f' (B theta) * db‖ ≤
        (L + K * M) * |dd| + K * |db| * |a1 - b1| := by
    intro theta htheta
    have htheta_abs : |theta| ≤ 1 := by
      rw [abs_of_nonneg htheta.1]
      exact htheta.2
    have hAB : |A theta - B theta| ≤ |a1 - b1| + |dd| := by
      rw [hA_sub_B]
      calc
        |(a1 - b1) + theta * dd| ≤
            |a1 - b1| + |theta * dd| := abs_add_le _ _
        _ = |a1 - b1| + |theta| * |dd| := by rw [abs_mul]
        _ ≤ |a1 - b1| + 1 * |dd| := by
          gcongr
        _ = |a1 - b1| + |dd| := by ring
    have hsplit :
        f' (A theta) * da - f' (B theta) * db =
          f' (A theta) * dd + (f' (A theta) - f' (B theta)) * db := by
      rw [hda]
      ring
    rw [Real.norm_eq_abs, hsplit]
    calc
      |f' (A theta) * dd + (f' (A theta) - f' (B theta)) * db| ≤
          |f' (A theta) * dd| +
            |(f' (A theta) - f' (B theta)) * db| := abs_add_le _ _
      _ = |f' (A theta)| * |dd| +
          |f' (A theta) - f' (B theta)| * |db| := by rw [abs_mul, abs_mul]
      _ ≤ L * |dd| + (K * |A theta - B theta|) * |db| := by
        gcongr
        · exact hder_bound (A theta) (hA_mem theta htheta)
        · exact hder_lip (A theta) (hA_mem theta htheta)
            (B theta) (hB_mem theta htheta)
      _ ≤ L * |dd| + (K * (|a1 - b1| + |dd|)) * |db| := by
        gcongr
      _ ≤ (L + K * M) * |dd| + K * |db| * |a1 - b1| := by
        have hKdd : 0 ≤ K * |dd| := mul_nonneg hK (abs_nonneg _)
        have hx := mul_le_mul_of_nonneg_left hdb_abs hKdd
        nlinarith
  have hmv : |phi 1 - phi 0| ≤
      (L + K * M) * |dd| + K * |db| * |a1 - b1| := by
    have hraw := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hphi_der hphi_bound (convex_Icc (0 : ℝ) 1)
      (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
      (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
    simpa [Real.norm_eq_abs] using hraw
  have hphi_values :
      phi 1 - phi 0 = (f a2 - f b2) - (f a1 - f b1) := by
    dsimp [phi, A, B, da, db]
    ring_nf
  rw [hphi_values] at hmv
  have habsh : 0 < |h| := abs_pos.mpr hh
  have hbase_abs : |db| / |h| ≤ DU := by
    rw [← abs_div]
    simpa only [db] using hbase_quot
  rw [abs_div]
  calc
    |(f a2 - f b2) - (f a1 - f b1)| / |h| ≤
        ((L + K * M) * |dd| + K * |db| * |a1 - b1|) / |h| :=
      (div_le_div_iff_of_pos_right habsh).2 hmv
    _ = (L + K * M) * (|dd| / |h|) +
          K * (|db| / |h|) * |a1 - b1| := by field_simp
    _ ≤ (L + K * M) * (|dd| / |h|) +
          K * DU * |a1 - b1| := by
      gcongr
    _ = (L + K * M) * |dd / h| + K * DU * |a1 - b1| := by
      rw [abs_div]
    _ = (L + K * M) * |((a2 - b2) - (a1 - b1)) / h| +
      K * DU * |a1 - b1| := by rfl
