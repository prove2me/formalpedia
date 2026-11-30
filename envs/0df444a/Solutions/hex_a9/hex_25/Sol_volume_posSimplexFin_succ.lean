-- Prove2me | solution 1 for volume_posSimplexFin_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:28.661929+00:00
-- url     : https://prove2.me/submissions/733c3fc1-ea4f-4d1b-b3ce-5d0c8c4f303c

module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
public import Theorems.hex_aa.hex_f6.Thm_measurableSet_posSimplexFinSuccSlices
public import Theorems.hex_9b.hex_d0.Thm_image_posSimplexFin_piFinSuccAbove
public import Theorems.hex_9b.hex_a0.Thm_preimage_posSimplexFinSuccSlices_of_mem
public import Theorems.hex_77.hex_98.Thm_preimage_posSimplexFinSuccSlices_eq_empty_of_not_mem
public import Theorems.hex_a9.hex_36.Thm_lintegral_Icc_sub_pow_div_factorial

set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section
theorem _root_.solution (n : ℕ)
    (ih : ∀ r : ℝ, 0 ≤ r → volume (posSimplexFin n r) =
      ENNReal.ofReal r ^ n / Nat.factorial n)
    (r : ℝ) (hr : 0 ≤ r) :
    volume (posSimplexFin (n + 1) r) =
      ENNReal.ofReal r ^ (n + 1) / Nat.factorial (n + 1) := by
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let T := posSimplexFinSuccSlices n r
  have hT : MeasurableSet T := measurableSet_posSimplexFinSuccSlices n r
  have he : e '' posSimplexFin (n + 1) r = T :=
    image_posSimplexFin_piFinSuccAbove n r
  have hmp := volume_preserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => ℝ) 0
  have hv := hmp.measure_preimage hT.nullMeasurableSet
  calc
    volume (posSimplexFin (n + 1) r) = volume (e ⁻¹' T) := by
      congr 1
      exact (Set.preimage_eq_iff_eq_image e.bijective |>.2 he.symm).symm
    _ = volume T := hv
    _ = ENNReal.ofReal r ^ (n + 1) / Nat.factorial (n + 1) := by
      change (volume.prod volume) T = _
      rw [Measure.prod_apply hT]
      calc
        (∫⁻ t, volume (Prod.mk t ⁻¹' T)) =
            ∫⁻ t in Set.Icc (0 : ℝ) r,
              ENNReal.ofReal (r - t) ^ n / Nat.factorial n := by
          rw [← lintegral_indicator measurableSet_Icc]
          apply lintegral_congr
          intro t
          simp only [Set.indicator_apply]
          split_ifs with ht
          · rw [preimage_posSimplexFinSuccSlices_of_mem n r t ht,
              ih (r - t) (sub_nonneg.mpr ht.2)]
          · have hempty : Prod.mk t ⁻¹' T = ∅ :=
              preimage_posSimplexFinSuccSlices_eq_empty_of_not_mem n r t ht
            rw [hempty, measure_empty]
        _ = ENNReal.ofReal r ^ (n + 1) / Nat.factorial (n + 1) :=
          lintegral_Icc_sub_pow_div_factorial n r hr
