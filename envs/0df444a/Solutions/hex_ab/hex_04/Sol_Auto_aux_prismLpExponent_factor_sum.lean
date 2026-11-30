-- Prove2me | solution 1 for Auto.aux_prismLpExponent_factor_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:27:38.320722+00:00
-- url     : https://prove2.me/submissions/14dd2f61-7759-4750-84a7-609ab18afa21

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_6c.hex_a8.Thm_Auto_aux_prismLpExponent_simplex_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ hi : (Fin k → Fin 2) × Fin (n - k + 1),
      ((aux_prismLpExponent n k hk hkn hi.2 : ℝ)⁻¹) = 1 := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    (∑ h : Fin k → Fin 2, ∑ i : Fin (n - k + 1),
        ((aux_prismLpExponent n k hk hkn i : ℝ)⁻¹)) =
        ∑ _h : Fin k → Fin 2, ((2 : ℝ) ^ k)⁻¹ := by
      apply Finset.sum_congr rfl
      intro h _
      exact aux_prismLpExponent_simplex_sum n k hk hkn
    _ = 1 := by
      simp [Nat.cast_pow]
end Auto
