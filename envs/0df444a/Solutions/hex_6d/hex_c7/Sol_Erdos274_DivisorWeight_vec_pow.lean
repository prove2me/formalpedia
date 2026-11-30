-- Prove2me | solution 1 for Erdos274.DivisorWeight.vec_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:31.029561+00:00
-- url     : https://prove2.me/submissions/9c3a9249-1708-4213-8b15-362ad4d0b88b

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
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
omit [Fintype ι]
namespace Erdos274.DivisorWeight
theorem _root_.solution [DecidableEq ι] (i : ι) (k : ℕ) : vec q (q i ^ k) = Pi.single i k := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [vec, (hq j).factorization_pow]
  · simp [vec, (hq i).factorization_pow, hqi.eq_iff, hji]
end Erdos274.DivisorWeight
