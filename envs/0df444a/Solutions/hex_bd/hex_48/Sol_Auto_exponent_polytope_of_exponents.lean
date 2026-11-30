-- Prove2me | solution 1 for Auto.exponent_polytope_of_exponents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:10:51.979453+00:00
-- url     : https://prove2.me/submissions/0e3aa706-663f-4e19-b483-68669d62cc55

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

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {m : ℕ} (hm : 2 ≤ m)
    (p : Fin m → ℝ≥0∞) (_hp : ∀ i, 1 ≤ p i) :
    (fun i ↦ ((p i)⁻¹).toReal) ∈ endpointPolytope m ↔
      (∑ i, ((p i)⁻¹).toReal) = 1 / 2 ∧
        ∀ I : Finset (Fin m), I.Nonempty →
          (2 : ℝ) ^ I.card / (2 : ℝ) ^ (m + 1) ≤ ∑ i ∈ I, ((p i)⁻¹).toReal :=
  exponent_polytope hm _
end Auto
