-- Prove2me | solution 1 for Erdos274.DivisorWeight.W_fib
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:55.347131+00:00
-- url     : https://prove2.me/submissions/e4d91e07-043e-436e-b082-8ce6ecb996f1

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_ca.hex_a4.Thm_Erdos274_DivisorWeight_fib_eq_shift
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_72.hex_7a.Thm_Erdos274_ExpWeight_W_pi
public import Theorems.hex_1b.hex_38.Thm_Erdos274_ExpWeight_W_shift
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.ExpWeight.W_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}
variable [Fintype ι]
namespace Erdos274.DivisorWeight
theorem _root_.solution {v b : ι → ℕ} (hb : b ≤ v) (r : ι → ℝ≥0∞) :
    W r (fib v b) = w r b * ∏ i, if b i < v i then 1 else (1 - r i)⁻¹ := by
  rw [fib_eq_shift hb, W_shift, W_pi]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · have h0 : ∀ m ≠ 0, ({0} : Set ℕ).indicator (fun x ↦ r i ^ x) m = 0 :=
      fun m hm ↦ indicator_of_notMem (by simpa using hm) _
    rw [tsum_eq_single 0 h0]
    simp
  · simp [ENNReal.tsum_geometric]
end Erdos274.DivisorWeight
