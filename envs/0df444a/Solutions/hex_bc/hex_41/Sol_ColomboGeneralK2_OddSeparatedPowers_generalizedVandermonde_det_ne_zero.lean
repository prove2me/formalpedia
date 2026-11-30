-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.generalizedVandermonde_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:22:47.737123+00:00
-- url     : https://prove2.me/submissions/c9ac97c5-7278-4c83-b9e4-9315dde2ced9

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
import Theorems.hex_e6.hex_08.Thm_ColomboGeneralK2_OddSeparatedPowers_signVariations_lt_card_support
import Theorems.hex_37.hex_71.Thm_ColomboGeneralK2_OddSeparatedPowers_support_sum_monomial_subset

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution {m : Nat} {x : Fin m → ℝ}
    {e : Fin m → Nat} (hxpos : ∀ i, 0 < x i) (hxin : Function.Injective x)
    (hein : Function.Injective e) : (generalizedVandermonde m x e).det ≠ 0 := by
  intro hdet
  obtain ⟨a, ha, hMa⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let P : ℝ[X] := ∑ j, Polynomial.monomial (e j) (a j)
  have hP : P ≠ 0 := by
    intro hzero
    apply ha
    funext j
    have hcoeff := congr_arg (fun Q : ℝ[X] ↦ Q.coeff (e j)) hzero
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single j] at hcoeff
    · simpa using hcoeff
    · intro k hk hkj
      rw [if_neg]
      exact fun h ↦ hkj (hein h)
    · simp
  have hroot (i : Fin m) : x i ∈ P.roots := by
    rw [Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    have hi := congr_fun hMa i
    simpa [P, Polynomial.eval_finsetSum, generalizedVandermonde, Matrix.mulVec,
      dotProduct, mul_comm] using hi
  have hroot_count : m ≤ P.roots.countP (0 < ·) := by
    rw [Multiset.countP_eq_card_filter]
    calc
      m = (Finset.univ.image x).card := by
        rw [Finset.card_image_of_injective _ hxin, Finset.card_univ, Fintype.card_fin]
      _ ≤ (P.roots.filter (0 < ·)).toFinset.card := by
        apply Finset.card_le_card
        intro u hu
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu
        obtain ⟨i, rfl⟩ := hu
        simp [hroot i, hxpos i]
      _ ≤ (P.roots.filter (0 < ·)).card :=
        Multiset.toFinset_card_le (P.roots.filter (0 < ·))
  have hsupport : P.support.card ≤ m := by
    calc
      P.support.card ≤ (Finset.univ.image e).card :=
        Finset.card_le_card (support_sum_monomial_subset e a)
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = m := by simp
  have hdesc := Polynomial.roots_countP_pos_le_signVariations P
  have hsv := signVariations_lt_card_support hP
  omega
end ColomboGeneralK2.OddSeparatedPowers
