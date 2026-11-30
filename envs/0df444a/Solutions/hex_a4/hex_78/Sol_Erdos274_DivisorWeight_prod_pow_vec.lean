-- Prove2me | solution 1 for Erdos274.DivisorWeight.prod_pow_vec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:00.732115+00:00
-- url     : https://prove2.me/submissions/c7e4524d-59e1-4829-8955-920192a1bf7d

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_a5.hex_de.Thm_Erdos274_DivisorWeight_factorization_prod_pow
public import Theorems.hex_90.hex_36.Thm_Erdos274_DivisorWeight_prod_pow_ne_zero
public import Theorems.hex_b2.hex_1d.Thm_Erdos274_DivisorWeight_factorization_prod_pow_apply
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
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
variable (hq : ∀ i, (q i).Prime)
include hq
variable (hqi : Function.Injective q)
include hqi
namespace Erdos274.DivisorWeight
theorem _root_.solution {d : ℕ} (hd : Smooth q d) : ∏ i, q i ^ vec q d i = d := by
  refine Nat.eq_of_factorization_eq (prod_pow_ne_zero hq _) hd.1 fun p ↦ ?_
  by_cases hp : ∃ i, q i = p
  · obtain ⟨j, rfl⟩ := hp
    rw [factorization_prod_pow_apply hq hqi]
    rfl
  · push Not at hp
    rw [factorization_prod_pow hq, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero fun i _ ↦ by simp [hp i]]
    refine (Finsupp.notMem_support_iff.mp fun h ↦ ?_).symm
    rw [Nat.support_factorization] at h
    obtain ⟨i, hi⟩ := hd.2 p h
    exact hp i hi
end Erdos274.DivisorWeight
