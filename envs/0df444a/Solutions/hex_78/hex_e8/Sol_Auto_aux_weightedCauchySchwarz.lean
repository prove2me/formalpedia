-- Prove2me | solution 1 for Auto.aux_weightedCauchySchwarz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:33:50.343996+00:00
-- url     : https://prove2.me/submissions/20178dd3-4aea-4e90-ac60-74357ebd7db0

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_e7.hex_14.Thm_Auto_aux_abs_integral_mul_le_holder

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w A B : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hA : MemLp (fun x => Real.sqrt (w x) * A x) 2 μ)
    (hB : MemLp (fun x => Real.sqrt (w x) * B x) 2 μ) :
    |∫ x, w x * A x * B x ∂μ| ≤
      (∫ x, |Real.sqrt (w x) * A x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫ x, |Real.sqrt (w x) * B x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  have hcs := aux_abs_integral_mul_le_holder μ
    (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
    (fun x => Real.sqrt (w x) * A x) (fun x => Real.sqrt (w x) * B x)
    (by simpa using hA) (by simpa using hB)
  convert hcs using 1
  apply congrArg abs
  apply integral_congr_ae
  filter_upwards [] with x
  calc
    w x * A x * B x =
        (Real.sqrt (w x) * Real.sqrt (w x)) * A x * B x := by
      nth_rw 1 [← Real.mul_self_sqrt (hw x)]
    _ = Real.sqrt (w x) * A x * (Real.sqrt (w x) * B x) := by ring
end Auto
