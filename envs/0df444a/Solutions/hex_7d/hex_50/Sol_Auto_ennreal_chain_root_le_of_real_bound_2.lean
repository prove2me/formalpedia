-- Prove2me | solution 2 for Auto.ennreal_chain_root_le_of_real_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:01:06.463454+00:00
-- url     : https://prove2.me/submissions/8de68bf6-055e-427c-8438-80d73e6e9d3b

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
public import Theorems.hex_80.hex_ca.Thm_Auto_ennreal_energy_eq_ofReal

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {B : Type*} [SeminormedAddCommGroup B]
    {J : ℕ} (a : ℕ → B) (N : Fin (J + 1) → ℕ) {r C q : ℝ}
    (hr : 0 < r)
    (hsum : (∑ j : Fin J, ‖a (N j.succ) - a (N j.castSucc)‖ ^ r) ≤ C ^ r * q) :
    (∑ j : Fin J,
      (‖a (N j.succ) - a (N j.castSucc)‖₊ : ℝ≥0∞) ^ r) ^ r⁻¹ ≤
      (ENNReal.ofReal (C ^ r * q)) ^ r⁻¹ := by
  rw [ennreal_energy_eq_ofReal a N hr.le]
  apply ENNReal.rpow_le_rpow
  · exact ENNReal.ofReal_le_ofReal hsum
  · exact inv_nonneg.mpr hr.le
end Auto
