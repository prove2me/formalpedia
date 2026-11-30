-- Prove2me | solution 1 for Auto.aux_interpolatedExponent_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:12:44.114513+00:00
-- url     : https://prove2.me/submissions/1069e3b1-619f-4133-ac97-7d4c49f9d2c6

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
public import Theorems.hex_bd.hex_48.Thm_Auto_exponent_polytope_of_exponents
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
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (p : Fin n → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hpoly : (fun i ↦ ((p i)⁻¹).toReal) ∈ endpointPolytope n) :
    ∀ i, p i ≠ ∞ := by
  intro i htop
  have hsingle := (exponent_polytope_of_exponents hn p hp).mp hpoly |>.2 {i}
    (Finset.singleton_nonempty i)
  have hzero : ((p i)⁻¹).toReal = 0 := by simp [htop]
  have hcontr : (2 : ℝ) ^ ({i} : Finset (Fin n)).card /
      (2 : ℝ) ^ (n + 1) ≤ 0 := by
    simpa only [Finset.sum_singleton, hzero] using hsingle
  have hpos : 0 < (2 : ℝ) ^ ({i} : Finset (Fin n)).card /
      (2 : ℝ) ^ (n + 1) := by positivity
  exact (not_le_of_gt hpos) hcontr
end Auto
