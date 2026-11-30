-- Prove2me | solution 1 for Auto.aux_interpolated_real_variable_estimate_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:23:14.407582+00:00
-- url     : https://prove2.me/submissions/e9005b30-129b-4716-97d9-c50504735220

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
public import Theorems.hex_2f.hex_ac.Thm_Auto_permutation_of_endpoint_estimate
public import Theorems.hex_93.hex_df.Thm_Auto_multilinear_interpolation_external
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
    (hsum : (∑ i, ((p i)⁻¹).toReal) = 1 / 2)
    (hlower : ∀ I : Finset (Fin n), I.Nonempty →
      (2 : ℝ) ^ I.card / (2 : ℝ) ^ (n + 1) ≤ ∑ i ∈ I, ((p i)⁻¹).toReal)
    (J : ℕ) (hJ : 0 < J) (t : Fin (J + 1) → ℝ)
    (ht : StrictMono t) (htpos : ∀ j, 0 < t j)
    (f : Fin n → rteRealVector n → ℝ) (hf : ∀ i, MemLp (f i) (p i) volume) :
    endpointEnergy J t unitIntervalKernel f ≤
      ENNReal.ofReal (C_interpolated_real_variable_estimate n) *
        ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (f i) (p i) volume ^ 2 := by
  exact (multilinear_interpolation_external hn p hp
    ((exponent_polytope_of_exponents hn p hp).mpr ⟨hsum, hlower⟩)
    J hJ t ht htpos (by
      intro π g
      simpa [jumpGrowth] using
        permutation_of_endpoint_estimate hn π J hJ t ht htpos g)).2 f hf
end Auto
