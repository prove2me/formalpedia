-- Prove2me | solution 1 for Auto.aux_rv_complex_product_expand_vec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:15:29.305686+00:00
-- url     : https://prove2.me/submissions/9548ba58-2ff3-4926-83a6-cb95eb9e73d3

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (g : Fin n → ℂ) :
    ∏ i, g i =
      ∑ ε : Fin n → Fin 2, aux_rv_complexComponentPhase ε *
        ∏ i, (if ε i = 0 then (g i).re else (g i).im : ℂ) := by
  calc
    ∏ i, g i = ∏ i, ∑ b : Fin 2,
        (if b = 0 then (1 : ℂ) else Complex.I) *
          (if b = 0 then (g i).re else (g i).im : ℂ) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, one_mul]
      symm
      calc
        (g i).re + Complex.I * (g i).im =
            (g i).re + (g i).im * Complex.I := by ring
        _ = g i := Complex.re_add_im _
    _ = ∑ ε : Fin n → Fin 2, ∏ i,
        (if ε i = 0 then (1 : ℂ) else Complex.I) *
          (if ε i = 0 then (g i).re else (g i).im : ℂ) := by
      rw [Fintype.prod_sum]
    _ = ∑ ε : Fin n → Fin 2, aux_rv_complexComponentPhase ε *
        ∏ i, (if ε i = 0 then (g i).re else (g i).im : ℂ) := by
      apply Finset.sum_congr rfl
      intro ε _
      rw [Finset.prod_mul_distrib]
      simp only [aux_rv_complexComponentPhase]
end Auto
