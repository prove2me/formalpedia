-- Prove2me | solution 1 for Auto.eLpNorm_complexComponent_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:22:31.893726+00:00
-- url     : https://prove2.me/submissions/8f5c1e44-7ce4-4118-9bad-8ac950ee83c1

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
theorem _root_.solution {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} (ε : Fin n → Fin 2) (f : Fin n → X → ℂ)
    (p : ℝ≥0∞) (i : Fin n) :
    eLpNorm (complexComponent ε f i) p μ ≤ eLpNorm (f i) p μ := by
  apply eLpNorm_mono_ae
  filter_upwards [] with x
  by_cases hε : ε i = 0
  · simpa [complexComponent, hε, Real.norm_eq_abs] using Complex.abs_re_le_norm (f i x)
  · simpa [complexComponent, hε, Real.norm_eq_abs] using Complex.abs_im_le_norm (f i x)
end Auto
