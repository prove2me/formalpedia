-- Prove2me | solution 1 for Hadamard.OrderOne.summable_norm_weierstrass_E_one_sub_one_of_summable_inv_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:05:22.621344+00:00
-- url     : https://prove2.me/submissions/23ad3b1d-3c8f-4555-b7f3-15d09c860a00

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Theorems.hex_de.hex_f6.Thm_Hadamard_OrderOne_finite_norm_le_of_summable_inv_norm_sq
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_94.hex_21.Thm_Hadamard_weierstrass_E_small_disk_norm_sub_one_le
import Theorems.hex_30.hex_06.Thm_Hadamard_weierstrass_E_zero_arg
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution {ι : Type} {z : ι → ℂ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i => (1 : ℝ) / ‖z i‖ ^ 2))
    (s : ℂ) :
    Summable (fun i : ι => ‖weierstrass_E 1 (s / z i) - 1‖) := by
  classical
  by_cases hs : s = 0
  · subst hs
    simp [weierstrass_E_zero_arg]
  · have hs_norm : 0 < ‖s‖ := norm_pos_iff.2 hs
    have hR : 0 < (2 : ℝ) * ‖s‖ := by nlinarith
    let S : Set ι := {i : ι | ‖z i‖ ≤ (2 : ℝ) * ‖s‖}
    have hSfinite : S.Finite :=
      finite_norm_le_of_summable_inv_norm_sq (z := z) hz0 h (R := (2 : ℝ) * ‖s‖) hR
    -- Split the norm-series into a finite “bad” part on `S` plus a summable tail on `Sᶜ`.
    have hS_part :
        Summable (fun i : ι => if i ∈ S then ‖weierstrass_E 1 (s / z i) - 1‖ else 0) := by
      refine summable_of_hasFiniteSupport ?_
      have hsupp : Function.support
          (fun i : ι => if i ∈ S then ‖weierstrass_E 1 (s / z i) - 1‖ else 0) ⊆ S := by
        intro i hi
        by_contra hnot
        have : (if i ∈ S then ‖weierstrass_E 1 (s / z i) - 1‖ else 0) ≠ 0 := by
          simpa [Function.support] using hi
        simp [hnot] at this
      exact hSfinite.subset hsupp
    -- Tail: for `i ∉ S`, we have `‖s / z i‖ ≤ 1/2`, so the genus‑1 bound applies.
    have hTail :
        Summable (fun i : ι => if i ∈ S then 0 else ‖weierstrass_E 1 (s / z i) - 1‖) := by
      have hu :
          Summable (fun i : ι => (4 * ‖s‖ ^ 2) * ((1 : ℝ) / ‖z i‖ ^ 2)) := by
        exact h.mul_left (4 * ‖s‖ ^ 2)
      refine Summable.of_nonneg_of_le
          (f := fun i : ι => (4 * ‖s‖ ^ 2) * ((1 : ℝ) / ‖z i‖ ^ 2))
          (g := fun i : ι => if i ∈ S then 0 else ‖weierstrass_E 1 (s / z i) - 1‖) ?_ ?_ hu
      · intro i
        by_cases hi : i ∈ S <;> simp [hi, norm_nonneg]
      · intro i
        by_cases hi : i ∈ S
        · have hnonneg :
              0 ≤ (4 * ‖s‖ ^ 2) * ((1 : ℝ) / ‖z i‖ ^ 2) := by
            positivity
          simpa [hi] using hnonneg
        · have hz_gt : (2 : ℝ) * ‖s‖ < ‖z i‖ := by
            have : ¬‖z i‖ ≤ (2 : ℝ) * ‖s‖ := by simpa [S] using hi
            exact lt_of_not_ge this
          have hz_pos : 0 < ‖z i‖ := norm_pos_iff.2 (hz0 i)
          have hratio : ‖s‖ / ‖z i‖ ≤ (1 / 2 : ℝ) := by
            refine (div_le_iff₀ hz_pos).2 ?_
            have hz_ge : (2 : ℝ) * ‖s‖ ≤ ‖z i‖ := le_of_lt hz_gt
            have := mul_le_mul_of_nonneg_left hz_ge (by positivity : 0 ≤ (1 / 2 : ℝ))
            simpa [mul_assoc] using this
          have hdiv : ‖s / z i‖ ≤ (1 / 2 : ℝ) := by
            simpa [norm_div] using hratio
          have hE :
              ‖weierstrass_E 1 (s / z i) - 1‖ ≤ (4 * ‖s‖ ^ 2) * ((1 : ℝ) / ‖z i‖ ^ 2) := by
            have hE' := weierstrass_E_small_disk_norm_sub_one_le (h := 1) (z := s / z i) hdiv
            simpa [pow_two, norm_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hE'
          simpa [hi] using hE
    -- Recombine.
    have :
        Summable (fun i : ι =>
          (if i ∈ S then ‖weierstrass_E 1 (s / z i) - 1‖ else 0) +
            (if i ∈ S then 0 else ‖weierstrass_E 1 (s / z i) - 1‖)) :=
      hS_part.add hTail
    have hsum :
        (fun i : ι =>
          (if i ∈ S then ‖weierstrass_E 1 (s / z i) - 1‖ else 0) +
            (if i ∈ S then 0 else ‖weierstrass_E 1 (s / z i) - 1‖))
          = (fun i : ι => ‖weierstrass_E 1 (s / z i) - 1‖) := by
      funext i
      by_cases hi : i ∈ S <;> simp [hi]
    simpa [hsum] using this
end Hadamard.OrderOne
