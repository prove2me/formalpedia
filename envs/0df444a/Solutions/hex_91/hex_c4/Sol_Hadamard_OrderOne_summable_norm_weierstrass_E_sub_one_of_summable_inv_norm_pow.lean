-- Prove2me | solution 1 for Hadamard.OrderOne.summable_norm_weierstrass_E_sub_one_of_summable_inv_norm_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:07:10.92852+00:00
-- url     : https://prove2.me/submissions/ddcd8346-c4d1-4a1e-96fc-185235189225

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Theorems.hex_56.hex_5b.Thm_Hadamard_OrderOne_finite_norm_le_of_summable_inv_norm_pow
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
theorem _root_.solution
    {ι : Type*} {z : ι → ℂ} {p : ℕ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i => (1 : ℝ) / ‖z i‖ ^ (p + 1)))
    (s : ℂ) :
    Summable (fun i : ι => ‖weierstrass_E p (s / z i) - 1‖) := by
  classical
  by_cases hs : s = 0
  · subst hs
    simp [weierstrass_E_zero_arg]
  · have hs_norm : 0 < ‖s‖ := norm_pos_iff.2 hs
    have hR : 0 < (2 : ℝ) * ‖s‖ := by nlinarith
    let S : Set ι := {i : ι | ‖z i‖ ≤ (2 : ℝ) * ‖s‖}
    have hSfinite : S.Finite :=
      finite_norm_le_of_summable_inv_norm_pow (z := z) (p := p) hz0 h (R := (2 : ℝ) * ‖s‖) hR
    -- Bad (finite) part.
    have hS_part :
        Summable (fun i : ι => if i ∈ S then ‖weierstrass_E p (s / z i) - 1‖ else 0) := by
      refine summable_of_hasFiniteSupport ?_
      have hsupp : Function.support
          (fun i : ι => if i ∈ S then ‖weierstrass_E p (s / z i) - 1‖ else 0) ⊆ S := by
        intro i hi
        by_contra hnot
        have : (if i ∈ S then ‖weierstrass_E p (s / z i) - 1‖ else 0) ≠ 0 := by
          simpa [Function.support] using hi
        simp [hnot] at this
      exact hSfinite.subset hsupp
    have hTail :
        Summable (fun i : ι => if i ∈ S then 0 else ‖weierstrass_E p (s / z i) - 1‖) := by
      have hu :
          Summable (fun i : ι => (4 * ‖s‖ ^ (p + 1)) * ((1 : ℝ) / ‖z i‖ ^ (p + 1))) := by
        exact h.mul_left (4 * ‖s‖ ^ (p + 1))
      refine Summable.of_nonneg_of_le
          (f := fun i : ι => (4 * ‖s‖ ^ (p + 1)) * ((1 : ℝ) / ‖z i‖ ^ (p + 1)))
          (g := fun i : ι => if i ∈ S then 0 else ‖weierstrass_E p (s / z i) - 1‖) ?_ ?_ hu
      · intro i
        by_cases hi : i ∈ S <;> simp [hi, norm_nonneg]
      · intro i
        by_cases hi : i ∈ S
        · have hnonneg :
              0 ≤ (4 * ‖s‖ ^ (p + 1)) * ((1 : ℝ) / ‖z i‖ ^ (p + 1)) := by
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
              ‖weierstrass_E p (s / z i) - 1‖ ≤ 4 * ‖s / z i‖ ^ (p + 1) :=
            weierstrass_E_small_disk_norm_sub_one_le (h := p) (z := s / z i) hdiv
          -- Rewrite `4 * ‖s/z i‖^(p+1)` as `(4 * ‖s‖^(p+1)) * (1/‖z i‖^(p+1))`.
          have hz_pos_pow : (0 : ℝ) < ‖z i‖ ^ (p + 1) := by positivity
          have hrw : 4 * ‖s / z i‖ ^ (p + 1)
              = (4 * ‖s‖ ^ (p + 1)) * ((1 : ℝ) / ‖z i‖ ^ (p + 1)) := by
            rw [norm_div, div_pow]
            field_simp
          have hfinal :
              ‖weierstrass_E p (s / z i) - 1‖ ≤
                (4 * ‖s‖ ^ (p + 1)) * ((1 : ℝ) / ‖z i‖ ^ (p + 1)) := by
            rw [← hrw]; exact hE
          simpa [hi] using hfinal
    have :
        Summable (fun i : ι =>
          (if i ∈ S then ‖weierstrass_E p (s / z i) - 1‖ else 0) +
            (if i ∈ S then 0 else ‖weierstrass_E p (s / z i) - 1‖)) :=
      hS_part.add hTail
    have hsum :
        (fun i : ι =>
          (if i ∈ S then ‖weierstrass_E p (s / z i) - 1‖ else 0) +
            (if i ∈ S then 0 else ‖weierstrass_E p (s / z i) - 1‖))
          = (fun i : ι => ‖weierstrass_E p (s / z i) - 1‖) := by
      funext i
      by_cases hi : i ∈ S <;> simp [hi]
    simpa [hsum] using this
end Hadamard.OrderOne
