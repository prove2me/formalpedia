-- Prove2me | solution 1 for Auto.aux_caseOne_u0_occurrence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:47.26007+00:00
-- url     : https://prove2.me/submissions/c7249bac-cc01-4244-a36d-f567e8a843cc

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d8.hex_5c.Thm_Auto_aux_caseOne_scaledBracketBumpReal_le_inv
public import Theorems.hex_fd.hex_1d.Thm_Auto_aux_caseOne_scaledBracketBumpReal_product_integrable
public import Theorems.hex_a4.hex_c7.Thm_Auto_aux_caseOneExactSlotTerm_nonneg
public import Theorems.hex_cb.hex_2c.Thm_Auto_aux_caseOne_threeBump_to_exactSlots
public import Theorems.hex_ab.hex_db.Thm_Auto_aux_caseOne_m1_zero_to_exactSlots
public import Theorems.hex_1b.hex_45.Thm_Auto_aux_caseOne_zero_coefficients_absorb
public import Theorems.hex_a2.hex_6f.Thm_Auto_aux_caseOne_u0_min_product
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) (lam : ℤ → ℝ)
    (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (j : ℤ) (w0 w1 : ℝ)
    (hu : q.2 = 0)
    (hscale0 : q.1 0 j / lam j ≤ Real.rpow 2 (-(d : ℝ)))
    (hscale1 : q.1 1 j / lam j ≤ Real.rpow 2 (-(d : ℝ))) :
    (∫ p : ℝ, min 1 ((lam j)⁻¹ * |p|) *
      (scaledBracketBumpReal 2 (lam j) w0 +
        scaledBracketBumpReal 2 (lam j) (w0 + p)) *
      scaledBracketBump 2 (q.1 0 j) (-w1 - p) *
      scaledBracketBump 2 (q.1 1 j) (w1 - p)) ≤
      16 * Real.rpow 2 (-((d : ℝ) / 2)) *
        max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
          (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
            C_twoBumpEstimate (3 / 2) (3 / 2)) *
          ∑ r : Fin 5, aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) r := by
  let t0 : ℝ := q.1 0 j
  let t1 : ℝ := q.1 1 j
  let L : ℝ := lam j
  let r : ℝ := Real.rpow 2 (-((d : ℝ) / 2))
  let T : ℝ → ℝ := fun p =>
    scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)
  let A : ℝ := scaledBracketBumpReal 2 L w0
  let B : ℝ → ℝ := fun p => scaledBracketBumpReal 2 L (w0 + p)
  let X : ℝ := A * ∫ p : ℝ, T p
  let Y : ℝ := ∫ p : ℝ, B p * T p
  let S : ℝ := ∑ r : Fin 5, aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) r
  let f : ℝ → ℝ := fun p => min 1 (L⁻¹ * |p|) * (A + B p) *
    scaledBracketBump 2 t0 (-w1 - p) * scaledBracketBump 2 t1 (w1 - p)
  let g0 : ℝ → ℝ := fun p => A * T p
  let g1 : ℝ → ℝ := fun p => B p * T p
  have hL : 0 < L := by exact (hlam j).1
  have ht0 : 0 < t0 := by exact (hq 0 j).1
  have ht1 : 0 < t1 := by exact (hq 1 j).1
  have hpowle : Real.rpow 2 (-(d : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have ht0L : t0 ≤ L := by
    have hquot : t0 / L ≤ 1 := by simpa [t0, L] using hscale0.trans hpowle
    calc
      t0 = (t0 / L) * L := by field_simp [ne_of_gt hL]
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right hquot hL.le
      _ = L := by ring
  have ht1L : t1 ≤ L := by
    have hquot : t1 / L ≤ 1 := by simpa [t1, L] using hscale1.trans hpowle
    calc
      t1 = (t1 / L) * L := by field_simp [ne_of_gt hL]
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right hquot hL.le
      _ = L := by ring
  have ht0half : t0 / (2 * L) ≤ Real.rpow 2 (-(d : ℝ)) := by
    calc
      t0 / (2 * L) = (1 / 2 : ℝ) * (t0 / L) := by
        field_simp [ne_of_gt hL]
      _ ≤ t0 / L := by
        have hnon : 0 ≤ t0 / L := div_nonneg ht0.le hL.le
        nlinarith
      _ ≤ Real.rpow 2 (-(d : ℝ)) := by simpa [t0, L] using hscale0
  have ht1half : t1 / (2 * L) ≤ Real.rpow 2 (-(d : ℝ)) := by
    calc
      t1 / (2 * L) = (1 / 2 : ℝ) * (t1 / L) := by
        field_simp [ne_of_gt hL]
      _ ≤ t1 / L := by
        have hnon : 0 ≤ t1 / L := div_nonneg ht1.le hL.le
        nlinarith
      _ ≤ Real.rpow 2 (-(d : ℝ)) := by simpa [t1, L] using hscale1
  have hTnon (p : ℝ) : 0 ≤ T p := by
    dsimp [T]
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ ht0)
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht1)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact aux_scaledBracketBumpReal_nonneg _ _ _ hL
  have hB (p : ℝ) : 0 ≤ B p := by
    dsimp [B]
    exact aux_scaledBracketBumpReal_nonneg _ _ _ hL
  have hT : Integrable T := by
    have hbase := aux_caseOne_scaledBracketBumpReal_product_integrable
      (3 / 2 : ℝ) (3 / 2 : ℝ) t0 t1 (-w1) w1 (by norm_num) (by norm_num) ht0 ht1
    simpa [T] using hbase
  have hg0 : Integrable g0 := by
    simpa [g0] using hT.const_mul A
  have hg1 : Integrable g1 := by
    have hmajor : Integrable (fun p : ℝ => L⁻¹ * T p) := hT.const_mul L⁻¹
    refine hmajor.mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      have hBbase : Continuous (fun p : ℝ => 1 + |L⁻¹ * (w0 + p)|) := by fun_prop
      have ht0base : Continuous (fun p : ℝ => 1 + |t0⁻¹ * (-w1 - p)|) := by fun_prop
      have ht1base : Continuous (fun p : ℝ => 1 + |t1⁻¹ * (w1 - p)|) := by fun_prop
      have hBcont : Continuous (fun p : ℝ => scaledBracketBumpReal 2 L (w0 + p)) := by
        unfold scaledBracketBumpReal
        apply continuous_const.mul
        rw [continuous_iff_continuousAt]
        intro p
        exact hBbase.continuousAt.rpow_const (Or.inl (by positivity))
      have ht0cont : Continuous (fun p : ℝ =>
          scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p)) := by
        unfold scaledBracketBumpReal
        apply continuous_const.mul
        rw [continuous_iff_continuousAt]
        intro p
        exact ht0base.continuousAt.rpow_const (Or.inl (by positivity))
      have ht1cont : Continuous (fun p : ℝ =>
          scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) := by
        unfold scaledBracketBumpReal
        apply continuous_const.mul
        rw [continuous_iff_continuousAt]
        intro p
        exact ht1base.continuousAt.rpow_const (Or.inl (by positivity))
      change Continuous (fun p : ℝ => B p * T p)
      dsimp [B, T]
      convert hBcont.mul (ht0cont.mul ht1cont) using 1
      ext p
      rfl
    · filter_upwards [] with p
      have hle := aux_caseOne_scaledBracketBumpReal_le_inv 2 L (w0 + p) (by norm_num) hL
      have hmajorNonneg : 0 ≤ L⁻¹ * T p := mul_nonneg (inv_nonneg.mpr hL.le) (hTnon p)
      have hg1Nonneg : 0 ≤ g1 p := mul_nonneg (hB p) (hTnon p)
      simpa only [Real.norm_eq_abs, abs_of_nonneg hg1Nonneg, abs_of_nonneg hmajorNonneg] using
        mul_le_mul_of_nonneg_right hle (hTnon p)
  have hr : 0 ≤ r := by
    dsimp [r]
    exact Real.rpow_nonneg (by norm_num) _
  have hmajor : Integrable (fun p : ℝ => 2 * r * (g0 p + g1 p)) :=
    (hg0.add hg1).const_mul (2 * r)
  have hfn (p : ℝ) : 0 ≤ f p := by
    dsimp [f]
    have hmin : 0 ≤ min 1 (L⁻¹ * |p|) :=
      le_min (by norm_num) (mul_nonneg (inv_nonneg.mpr hL.le) (abs_nonneg _))
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hmin (add_nonneg hA (hB p)))
        (aux_scaledBracketBump_nonneg 2 ht0 _))
      (aux_scaledBracketBump_nonneg 2 ht1 _)
  have hpoint (p : ℝ) : f p ≤ 2 * r * (g0 p + g1 p) := by
    have hmin := aux_caseOne_u0_min_product d L t0 t1 p w1 hL ht0 ht1 ht0half ht1half
    have hAB : 0 ≤ A + B p := add_nonneg hA (hB p)
    dsimp [f, g0, g1, T]
    calc
      min 1 (L⁻¹ * |p|) * (A + B p) *
          scaledBracketBump 2 t0 (-w1 - p) * scaledBracketBump 2 t1 (w1 - p) =
          (A + B p) *
            (min 1 (L⁻¹ * |p|) * scaledBracketBump 2 t0 (-w1 - p) *
              scaledBracketBump 2 t1 (w1 - p)) := by ring
      _ ≤ (A + B p) *
          (2 * r * scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
            scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) :=
        mul_le_mul_of_nonneg_left hmin hAB
      _ = 2 * r *
          (A * (scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
            scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) +
            B p * (scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
              scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p))) := by ring
  have hint : (∫ p : ℝ, f p) ≤ ∫ p : ℝ, 2 * r * (g0 p + g1 p) :=
    integral_mono_of_nonneg (ae_of_all _ hfn) hmajor (ae_of_all _ hpoint)
  have hS : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun r _ =>
      aux_caseOneExactSlotTerm_nonneg lam hlam q hq j (w0 - w1, w0 + w1) r
  have hX : X ≤ C_twoBumpEstimate (3 / 2) (3 / 2) * S := by
    dsimp [X, A, T, S]
    simpa [t0, t1, L] using aux_caseOne_m1_zero_to_exactSlots lam hlam q hq j w0 w1 hu
  have hY : Y ≤ 16 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
      C_twoBumpEstimate (3 / 2) (3 / 2) * S := by
    dsimp [Y, B, T, S]
    simpa [t0, t1, L, mul_assoc] using
      aux_caseOne_threeBump_to_exactSlots lam hlam q hq j w0 w1 hu ht0L ht1L
  have habsorb := aux_caseOne_zero_coefficients_absorb S X Y hS hX hY
  calc
    (∫ p : ℝ, min 1 ((lam j)⁻¹ * |p|) *
      (scaledBracketBumpReal 2 (lam j) w0 + scaledBracketBumpReal 2 (lam j) (w0 + p)) *
      scaledBracketBump 2 (q.1 0 j) (-w1 - p) *
      scaledBracketBump 2 (q.1 1 j) (w1 - p)) = ∫ p : ℝ, f p := by rfl
    _ ≤ ∫ p : ℝ, 2 * r * (g0 p + g1 p) := hint
    _ = 2 * r * (X + Y) := by
      rw [integral_const_mul, integral_add hg0 hg1]
      dsimp only [g0, g1, X, Y]
      rw [integral_const_mul]
    _ ≤ 2 * r *
        (8 * max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
          (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
            C_twoBumpEstimate (3 / 2) (3 / 2)) * S) :=
      mul_le_mul_of_nonneg_left habsorb (mul_nonneg (by norm_num) hr)
    _ = 16 * Real.rpow 2 (-((d : ℝ) / 2)) *
        max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
          (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
            C_twoBumpEstimate (3 / 2) (3 / 2)) *
          ∑ r : Fin 5, aux_caseOneExactSlotTerm lam q j (w0 - w1, w0 + w1) r := by
      dsimp [r, S]
      ring
end Auto
