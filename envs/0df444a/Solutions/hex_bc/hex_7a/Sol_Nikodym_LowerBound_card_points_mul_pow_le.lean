-- Prove2me | solution 1 for Nikodym.LowerBound.card_points_mul_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:46:29.922554+00:00
-- url     : https://prove2.me/submissions/8340df46-364b-4bee-8c4b-c0e23ca5310f

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
import Theorems.hex_6d.hex_06.Thm_Nikodym_LowerBound_pow_le_factorial_mul_choose
import Theorems.hex_67.hex_f0.Thm_Nikodym_LowerBound_factorial_mul_choose_le_pow
import Theorems.hex_1b.hex_e0.Thm_Nikodym_LowerBound_card_points_mul_choose_le

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Filter Topology
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (H : AlgebraInterface K d) {I : Ideal (MvPolynomial (Fin d) K)} (hI : I.IsPrime)
variable [DecidablePred fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x)]
include H hI
namespace Nikodym.LowerBound
theorem _root_.solution {r : ℕ} (hr : 1 ≤ r) :
    #(univ.filter fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x)) * r ^ quotDim I ≤
      degree I * (Fintype.card F * r + (d * Fintype.card F + quotDim I)) ^ quotDim I := by
  set N := #(univ.filter fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x))
  set k := quotDim I
  set q := Fintype.card F
  set U := q * (r - 1) + d * (q - 1)
  have hU : U + k ≤ q * r + (d * q + k) := by
    have h1 : q * (r - 1) ≤ q * r := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : d * (q - 1) ≤ d * q := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  calc N * r ^ k ≤ N * (k.factorial * (r + k - 1).choose k) :=
        Nat.mul_le_mul_left _ (pow_le_factorial_mul_choose r k)
    _ = k.factorial * (N * (r + k - 1).choose k) := by ring
    _ ≤ k.factorial * (degree I * (U + k).choose k) :=
        Nat.mul_le_mul_left _ (card_points_mul_choose_le H hI hr)
    _ = degree I * (k.factorial * (U + k).choose k) := by ring
    _ ≤ degree I * (U + k) ^ k := Nat.mul_le_mul_left _ (factorial_mul_choose_le_pow U k)
    _ ≤ degree I * (q * r + (d * q + k)) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU k)
end Nikodym.LowerBound
