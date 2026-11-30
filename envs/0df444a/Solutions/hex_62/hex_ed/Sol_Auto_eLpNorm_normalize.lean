-- Prove2me | solution 1 for Auto.eLpNorm_normalize
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:09:23.730168+00:00
-- url     : https://prove2.me/submissions/b876eb34-8a0c-43cc-bd22-7d69b6f30db6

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

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {α : Type*} [MeasurableSpace α]
    (p : ℝ≥0∞) (μ : Measure α) (f : α → ℝ)
    (hzero : eLpNorm f p μ ≠ 0) (htop : eLpNorm f p μ ≠ ∞) :
    eLpNorm ((eLpNorm f p μ).toReal⁻¹ • f) p μ = 1 := by
  let q : ℝ≥0∞ := eLpNorm f p μ
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos hzero htop
  rw [eLpNorm_const_smul]
  change ‖q.toReal⁻¹‖ₑ * q = 1
  rw [Real.enorm_eq_ofReal (inv_nonneg.mpr hqpos.le),
    ENNReal.ofReal_inv_of_pos hqpos, ENNReal.ofReal_toReal htop,
    ENNReal.inv_mul_cancel hzero htop]
end Auto
