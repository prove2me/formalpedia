-- Prove2me | solution 1 for Annulus.excessF_pieceFam_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:49.027627+00:00
-- url     : https://prove2.me/submissions/ba6cfd03-72cc-4dbb-ab08-53fb08fbc853

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Theorems.hex_93.hex_77.Thm_Annulus_volume_line
public import Theorems.hex_c3.hex_fa.Thm_Annulus_volume_extra_le
public import Theorems.hex_e9.hex_f4.Thm_Annulus_countF_pieceFam_le
public import Theorems.hex_ec.hex_e3.Thm_Annulus_measurableSet_extra

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) {w : ℝ} (hw : 0 < w) :
    excessF (pieceFam P hw) ≤ excessF P + ENNReal.ofReal (Fintype.card ι * (2 * w)) := by
  set N : Set Plane := ⋃ i, ⋃ j : ℕ,
    {x | inner ℝ x (P i).n = (P i).mid - nPieces (P i) w * w / 2 + j * w}
  have hN : volume N = 0 :=
    measure_iUnion_null fun i => measure_iUnion_null fun j => volume_line _ (P i).norm_n _
  have hae : ∀ᵐ x ∂(volume.restrict unitDisk), ((countF (pieceFam P hw) x : ℝ≥0∞) - 1) ≤
      ((countF P x : ℝ≥0∞) - 1) + ∑ i, (enlarged (P i) w \ (P i).carrier).indicator 1 x := by
    refine ae_restrict_of_ae ?_
    have : ∀ᵐ x ∂volume, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
    filter_upwards [this] with x hx
    have hx' : ∀ i, ∀ j : ℕ, inner ℝ x (P i).n ≠
        (P i).mid - nPieces (P i) w * w / 2 + j * w := by
      intro i j h
      exact hx (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, h⟩⟩)
    refine (tsub_le_tsub_right (countF_pieceFam_le P hw hx') 1).trans ?_
    rw [tsub_le_iff_right]
    calc (countF P x : ℝ≥0∞) + ∑ i, (enlarged (P i) w \ (P i).carrier).indicator 1 x
        ≤ ((countF P x : ℝ≥0∞) - 1 + 1) + ∑ i, (enlarged (P i) w \ (P i).carrier).indicator 1 x := by
          gcongr; exact le_tsub_add
      _ = _ := by ring
  unfold excessF
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_add_right _ (Finset.measurable_sum _ fun i _ =>
    measurable_one.indicator (measurableSet_extra (P i) w))]
  gcongr
  rw [lintegral_finset_sum _ fun i _ => measurable_one.indicator (measurableSet_extra (P i) w)]
  calc ∑ i, ∫⁻ x in unitDisk, (enlarged (P i) w \ (P i).carrier).indicator 1 x
      = ∑ i, volume ((enlarged (P i) w \ (P i).carrier) ∩ unitDisk) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_indicator_one (measurableSet_extra (P i) w),
          Measure.restrict_apply (measurableSet_extra (P i) w)]
    _ ≤ ∑ _i : ι, ENNReal.ofReal (2 * w) := Finset.sum_le_sum fun i _ => volume_extra_le _ hw
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
end Annulus
