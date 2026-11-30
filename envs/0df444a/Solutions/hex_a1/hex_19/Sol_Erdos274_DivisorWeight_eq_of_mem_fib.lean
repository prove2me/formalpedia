-- Prove2me | solution 1 for Erdos274.DivisorWeight.eq_of_mem_fib
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:23.37382+00:00
-- url     : https://prove2.me/submissions/47279ba5-468e-4d88-9f45-8e41b71b009e

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_bb.hex_37.Thm_Erdos274_DivisorWeight_Smooth_of_dvd
public import Theorems.hex_31.hex_28.Thm_Erdos274_DivisorWeight_vec_injOn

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
theorem _root_.solution [Finite ι] {n e e' : ℕ} (hn : Smooth q n) (he : e ∈ n.divisors)
    (he' : e' ∈ n.divisors) {z : ι → ℕ} (hz : z ∈ fib (vec q n) (vec q e))
    (hz' : z ∈ fib (vec q n) (vec q e')) : e = e' :=
  vec_injOn hq hqi (hn.of_dvd (Nat.dvd_of_mem_divisors he))
    (hn.of_dvd (Nat.dvd_of_mem_divisors he')) (funext fun i ↦ (hz i).symm.trans (hz' i))
end Erdos274.DivisorWeight
