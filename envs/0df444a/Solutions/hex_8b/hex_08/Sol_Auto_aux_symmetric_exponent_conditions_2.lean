-- Prove2me | solution 2 for Auto.aux_symmetric_exponent_conditions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:22:12.822803+00:00
-- url     : https://prove2.me/submissions/b139e235-7233-432a-8a45-c54002563b6a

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
public import Theorems.hex_36.hex_cc.Thm_Auto_exponent_polytope
public import Theorems.hex_3f.hex_31.Thm_Auto_aux_symmetricExponent_mem_endpointPolytope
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
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) :
    (∀ _i : Fin n, 1 ≤ (2 * n : ℝ≥0∞)) ∧
      (∑ _i : Fin n, ((2 * n : ℝ≥0∞)⁻¹).toReal) = 1 / 2 ∧
        ∀ I : Finset (Fin n), I.Nonempty →
          (2 : ℝ) ^ I.card / (2 : ℝ) ^ (n + 1) ≤
            ∑ _i ∈ I, ((2 * n : ℝ≥0∞)⁻¹).toReal := by
  have hmem := aux_symmetricExponent_mem_endpointPolytope hn
  have hpoly := (exponent_polytope hn (fun _ : Fin n ↦ (2 * n : ℝ)⁻¹)).mp hmem
  have heq : ∀ i : Fin n, ((2 * n : ℝ≥0∞)⁻¹).toReal = (2 * n : ℝ)⁻¹ := by
    intro i
    simp only [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_natCast]
  constructor
  · intro _i
    exact_mod_cast (show 1 ≤ 2 * n by omega)
  constructor
  · convert hpoly.1 using 1
    apply Finset.sum_congr rfl
    intro i _
    exact heq i
  · intro I hI
    convert hpoly.2 I hI using 1
    apply Finset.sum_congr rfl
    intro i _
    exact heq i
end Auto
