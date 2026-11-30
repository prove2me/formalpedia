-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.rectangular_det_mul_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:22:29.620173+00:00
-- url     : https://prove2.me/submissions/5699756d-a070-497b-b773-ecbbc9b93ade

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

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution {m n : Nat} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {p : Fin m → Fin n}
    (hp : ¬Function.Injective p) :
    (∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ *
      ∏ i, A (σ i) (p i) * B (p i) i) = 0 := by
  obtain ⟨i, j, hpij, hij⟩ : ∃ i j, p i = p j ∧ i ≠ j := by
    rw [Function.Injective] at hp
    push Not at hp
    exact hp
  exact
    Finset.sum_involution (fun σ _ ↦ σ * Equiv.swap i j)
      (fun σ _ ↦ by
        have hprod : (∏ x, A (σ x) (p x)) =
            ∏ x, A ((σ * Equiv.swap i j) x) (p x) :=
          Fintype.prod_equiv (Equiv.swap i j) _ _ (by simp [Equiv.apply_swap_eq_self hpij])
        simp [hprod, Equiv.Perm.sign_swap hij, -Equiv.Perm.sign_swap',
          Finset.prod_mul_distrib])
      (fun σ _ _ ↦ (not_congr Equiv.mul_swap_eq_iff).mpr hij)
      (fun _ _ ↦ Finset.mem_univ _) fun σ _ ↦ Equiv.mul_swap_involutive i j σ
end ColomboGeneralK2.OddSeparatedPowers
