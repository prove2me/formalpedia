-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_13_4_12
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:38:24.376846+00:00
-- url     : https://prove2.me/submissions/9a1c9215-9af1-41c7-be80-a049270c9099

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta
import Definitions.hex_08.hex_30.Def_RNotes_P2M_PartI_equation_13_4_8_aux
import Theorems.hex_2a.hex_66.Thm_RamanujanLostNotebook_PartI_equation_13_4_11
import Definitions.hex_b8.hex_e5.Def_RNotes_P2M_PartI_equation_13_4_11_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_13_4_12`

Title: Theta shift identity (13.4.12).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.4, p. 290, eq. (13.4.12).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
noncomputable section

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
theorem solution (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    ch13Theta (2*m+1) 4 q = 4 * (-1 : ℂ)^(m+1) * ((m+2 : ℤ) : ℂ) * q^(1-m*m-m) * deriv (ch13Theta 1 1) q +
      4 * (-1 : ℂ)^(m+1) * ((m+1 : ℤ) : ℂ) * ((m+2 : ℤ) : ℂ) * ((m+3 : ℤ) : ℂ) * q^(-m*m-m) * ch13Theta 1 1 q := by
  classical
  -- The shifted summands and the reflection polynomial.
  let W : ℤ → ℂ := fun x => (-1 : ℂ)^x * q^(x*x+x)
  let P4 : ℤ → ℂ := fun x => ch13Falling (x-m) 4
  let P3 : ℤ → ℂ := fun x => ch13Falling (x-m) 3
  let F : ℤ → ℂ := fun x => P4 x + 4*((m+2 : ℤ) : ℂ)*P3 x -
    4*((m+1 : ℤ) : ℂ)*((m+2 : ℤ) : ℂ)*((2*m+3 : ℤ) : ℂ)*(x : ℂ)
  let S : ℂ := (-1 : ℂ)^m * q^(-m*m-m)
  have hS : S ≠ 0 := by
    dsimp [S]
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) (zpow_ne_zero _ hq0)
  -- Sign and q-power identities for the shift `n = x - m`.
  have hneg : (-1 : ℂ)^(-m) = (-1 : ℂ)^m := by
    rw [show (-m : ℤ) = -(m) by ring, zpow_neg]
    have h2 : ((-1 : ℂ)^m) * ((-1 : ℂ)^m) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      exact Even.neg_one_zpow ⟨m, rfl⟩
    exact inv_eq_of_mul_eq_one_right h2
  have hsign : ∀ x : ℤ, (-1 : ℂ)^(x + -m) = (-1 : ℂ)^x * (-1 : ℂ)^m := by
    intro x
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hneg]
  have hqpow : ∀ x : ℤ, q^(x*x+x-m*m-m) = q^(-m*m-m) * q^(x*x+x) := by
    intro x
    rw [show (x*x+x-m*m-m : ℤ) = (-m*m-m) + (x*x+x) by ring, zpow_add₀ hq0]
  have hpoint4 : ∀ x : ℤ, (-1 : ℂ)^(x + -m) * ch13Falling (x + -m) 4 *
      q^((x + -m)*(x + -m) + (2*m+1)*(x + -m)) = S * (W x * P4 x) := by
    intro x
    dsimp [S, W, P4]
    rw [show (x + -m)*(x + -m) + (2*m+1)*(x + -m) = x*x+x-m*m-m by ring]
    rw [show ch13Falling (x + -m) 4 = ch13Falling (x - m) 4 by rw [sub_eq_add_neg]]
    rw [hsign x, hqpow x]
    ring
  have hpoint3 : ∀ x : ℤ, (-1 : ℂ)^(x + -m) * ch13Falling (x + -m) 3 *
      q^((x + -m)*(x + -m) + (2*m+1)*(x + -m)) = S * (W x * P3 x) := by
    intro x
    dsimp [S, W, P3]
    rw [show (x + -m)*(x + -m) + (2*m+1)*(x + -m) = x*x+x-m*m-m by ring]
    rw [show ch13Falling (x + -m) 3 = ch13Falling (x - m) 3 by rw [sub_eq_add_neg]]
    rw [hsign x, hqpow x]
    ring
  -- Summability of the three shifted summands.
  have hW4 : Summable (fun x => W x * P4 x) := by
    have h := (theta13_summable_zpow q hq0 hq (2*m+1) 4).comp_injective
      (Equiv.addRight (-m)).injective
    have h' : Summable (fun x => S * (W x * P4 x)) := by
      refine h.congr ?_
      intro x
      exact hpoint4 x
    refine (h'.mul_left S⁻¹).congr ?_
    intro x
    rw [← mul_assoc, inv_mul_cancel₀ hS, one_mul]
  have hW3 : Summable (fun x => W x * P3 x) := by
    have h := (theta13_summable_zpow q hq0 hq (2*m+1) 3).comp_injective
      (Equiv.addRight (-m)).injective
    have h' : Summable (fun x => S * (W x * P3 x)) := by
      refine h.congr ?_
      intro x
      exact hpoint3 x
    refine (h'.mul_left S⁻¹).congr ?_
    intro x
    rw [← mul_assoc, inv_mul_cancel₀ hS, one_mul]
  have hWx : Summable (fun x => W x * (x : ℂ)) := by
    have h := theta13_summable_zpow q hq0 hq 1 1
    refine h.congr ?_
    intro x
    dsimp [W]
    simp only [ch13Falling, Finset.range_one, Finset.prod_singleton,
      Nat.cast_zero, sub_zero]
    rw [show (x*x+x : ℤ) = x*x+1*x by ring]
    ring
  -- The reflection `x ↦ -x-1`.
  have hWe : ∀ x : ℤ, W (-x-1) = -W x := by
    intro x
    dsimp [W]
    rw [show (-x-1)*(-x-1)+(-x-1) = x*x+x by ring]
    have hs : (-1 : ℂ)^(-x-1) = -((-1 : ℂ)^x) := by
      rw [show (-x-1 : ℤ) = -(x+1) by ring, zpow_neg]
      rw [show ((-1 : ℂ)^(x+1)) = -((-1 : ℂ)^x) by
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, mul_neg, mul_one]]
      rw [inv_neg]
      have h2 : ((-1 : ℂ)^x) * ((-1 : ℂ)^x) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        exact Even.neg_one_zpow ⟨x, by ring⟩
      rw [inv_eq_of_mul_eq_one_right h2]
    rw [hs]
    rw [neg_mul]
  have hFe : ∀ x : ℤ, F (-x-1) = F x := by
    intro x
    dsimp [F, P4, P3]
    unfold ch13Falling
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_singleton,
      Finset.prod_empty, Nat.cast_zero, sub_zero, mul_one, one_mul,
      Nat.cast_one, Nat.cast_ofNat]
    push_cast
    ring
  have hWFsum : Summable (fun x => W x * F x) := by
    have h1 : (fun x => W x * F x) = fun x => W x * P4 x +
        4*((m+2:ℤ):ℂ) * (W x * P3 x) -
        4*((m+1:ℤ):ℂ)*((m+2:ℤ):ℂ)*((2*m+3:ℤ):ℂ) * (W x * (x:ℂ)) := by
      funext x
      dsimp [F]
      ring
    rw [h1]
    exact (hW4.add (hW3.mul_left _)).sub (hWx.mul_left _)
  have hWF : (∑' x : ℤ, W x * F x) = 0 := by
    have hanti : (∑' x : ℤ, W x * F x) = -(∑' x : ℤ, W x * F x) := by
      calc
        (∑' x : ℤ, W x * F x) = ∑' x : ℤ, W (-x-1) * F (-x-1) := by
          exact (((Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))).tsum_eq
            (fun x => W x * F x)).symm
        _ = ∑' x : ℤ, (-(W x * F x)) := by
          apply tsum_congr
          intro x
          rw [hWe x, hFe x]
          ring
        _ = -(∑' x : ℤ, W x * F x) := tsum_neg
    linear_combination hanti / 2
  -- The key relation between the three sums.
  have hkey : (∑' x : ℤ, W x * P4 x) + 4*((m+2 : ℤ) : ℂ)*(∑' x : ℤ, W x * P3 x) -
      4*((m+1 : ℤ) : ℂ)*((m+2 : ℤ) : ℂ)*((2*m+3 : ℤ) : ℂ)*(∑' x : ℤ, W x * (x : ℂ)) = 0 := by
    have hsplit : (∑' x : ℤ, W x * F x) =
        (∑' x : ℤ, W x * P4 x) + 4*((m+2 : ℤ) : ℂ)*(∑' x : ℤ, W x * P3 x) -
          4*((m+1 : ℤ) : ℂ)*((m+2 : ℤ) : ℂ)*((2*m+3 : ℤ) : ℂ)*(∑' x : ℤ, W x * (x : ℂ)) := by
      have h1 : (fun x => W x * F x) = fun x => W x * P4 x +
          4*((m+2:ℤ):ℂ) * (W x * P3 x) -
          4*((m+1:ℤ):ℂ)*((m+2:ℤ):ℂ)*((2*m+3:ℤ):ℂ) * (W x * (x:ℂ)) := by
        funext x
        dsimp [F]
        ring
      rw [h1]
      rw [Summable.tsum_sub (hW4.add (hW3.mul_left _)) (hWx.mul_left _)]
      rw [Summable.tsum_add hW4 (hW3.mul_left _)]
      rw [tsum_mul_left, tsum_mul_left]
    rw [hsplit] at hWF
    exact hWF
  -- The shifted series equalities.
  have hT4 : ch13Theta (2*m+1) 4 q = S * ∑' x : ℤ, W x * P4 x := by
    unfold ch13Theta
    rw [((Equiv.addRight (-m)).tsum_eq _).symm]
    simp only [Equiv.addRight]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro x
    exact hpoint4 x
  have hT3 : ch13Theta (2*m+1) 3 q = S * ∑' x : ℤ, W x * P3 x := by
    unfold ch13Theta
    rw [((Equiv.addRight (-m)).tsum_eq _).symm]
    simp only [Equiv.addRight]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro x
    exact hpoint3 x
  have hT1 : ch13Theta 1 1 q = ∑' x : ℤ, W x * (x : ℂ) := by
    unfold ch13Theta
    simp only [ch13Falling, Finset.prod_range_succ, Finset.range_one,
      Finset.prod_singleton, Nat.cast_zero, sub_zero, mul_one]
    apply tsum_congr
    intro x
    dsimp [W]
    ring
  -- The key identity for the theta functions.
  have hrel : ch13Theta (2*m+1) 4 q + 4*((m+2 : ℤ) : ℂ)*ch13Theta (2*m+1) 3 q -
      4*S*((m+1 : ℤ) : ℂ)*((m+2 : ℤ) : ℂ)*((2*m+3 : ℤ) : ℂ)*ch13Theta 1 1 q = 0 := by
    rw [hT4, hT3, hT1]
    linear_combination S * hkey
  -- Insert equation_13_4_11 and finish.
  have h11 := equation_13_4_11 q hq0 hq m
  have hT4eq : ch13Theta (2*m+1) 4 q = -4*((m+2 : ℤ) : ℂ)*ch13Theta (2*m+1) 3 q +
      4*S*((m+1 : ℤ) : ℂ)*((m+2 : ℤ) : ℂ)*((2*m+3 : ℤ) : ℂ)*ch13Theta 1 1 q := by
    linear_combination hrel
  rw [hT4eq, h11]
  dsimp [S]
  have hsign' : (-1 : ℂ)^(m+1) = -((-1 : ℂ)^m) := by
    rw [show (m+1 : ℤ) = m + 1 by ring, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
    ring
  rw [hsign']
  rw [show (1-m-m*m : ℤ) = 1-m*m-m by ring]
  push_cast
  ring
