-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.shiftedRight_minor_signed_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:23:50.190408+00:00
-- url     : https://prove2.me/submissions/6388b099-66cd-4e6b-8888-0b5c3bcfeb15

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Theorems.hex_a7.hex_21.Thm_ColomboGeneralK2_OddSeparatedPowers_generalizedVandermonde_det_pos

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution {m r : Nat} {c : ℝ} {z : Fin m → ℝ}
    (hz : StrictMono z) (hzpos : ∀ j, 0 < z j - c) (e : Fin m ↪o Fin (r + 1)) :
    0 < ((Fin.revPerm (n := m)).sign : ℝ) *
      ((shiftedRight m r c z).submatrix e id).det := by
  let t : Fin m → ℝ := fun j ↦ z j - c
  let ex : Fin m → Nat := fun k ↦ r - (e k.rev : Nat)
  have htpos : ∀ j, 0 < t j := hzpos
  have ht : StrictMono t := by
    intro i j hij
    dsimp [t]
    linarith [hz hij]
  have hex : StrictMono ex := by
    intro i j hij
    have hrev : j.rev < i.rev := by
      rw [Fin.rev_lt_rev]
      exact hij
    have heij : (e j.rev : Nat) < (e i.rev : Nat) := e.strictMono hrev
    have hei : (e i.rev : Nat) ≤ r := Nat.le_of_lt_succ (e i.rev).isLt
    have hej : (e j.rev : Nat) ≤ r := Nat.le_of_lt_succ (e j.rev).isLt
    dsimp [ex]
    omega
  have hG : 0 < (generalizedVandermonde m t ex).det :=
    generalizedVandermonde_det_pos htpos ht hex
  let R : Matrix (Fin m) (Fin m) ℝ := (shiftedRight m r c z).submatrix e id
  have hmatrix : R.transpose.submatrix id Fin.revPerm = generalizedVandermonde m t ex := by
    ext i k
    rfl
  rw [← hmatrix, Matrix.det_permute', Matrix.det_transpose] at hG
  exact hG
end ColomboGeneralK2.OddSeparatedPowers
