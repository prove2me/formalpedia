-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.LF.InvFun.prod_sub_prod_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:25:24.118528+00:00
-- url     : https://prove2.me/submissions/029ef2bb-6343-4609-bf82-4d971e0030f8

import Mathlib
import Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
import Theorems.hex_2c.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_LF_InvFun_pow_sub_pow_order

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.LF ReciprocityTheory.ChartRestriction.G.LF.InvFun
variable {σ R : Type} [CommRing R]
namespace ReciprocityTheory.ChartRestriction.G.LF.InvFun
theorem _root_.solution {ι : Type} (x y : ι → MvPowerSeries σ R) (n : ι → ℕ) (k : ℕ∞)
    (hxy : ∀ i, k ≤ (x i - y i).order) (hx : ∀ i, 1 ≤ (x i).order) (hy : ∀ i, 1 ≤ (y i).order)
    (s : Finset ι) :
    ((∑ i ∈ s, n i : ℕ) : ℕ∞) ≤ (∏ i ∈ s, x i ^ n i).order ∧
    ((∑ i ∈ s, n i : ℕ) : ℕ∞) ≤ (∏ i ∈ s, y i ^ n i).order ∧
    k + (∑ i ∈ s, n i : ℕ) ≤ (∏ i ∈ s, x i ^ n i - ∏ i ∈ s, y i ^ n i).order + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hP, hQ, hPQ⟩ := ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hxa : ((n a : ℕ) : ℕ∞) ≤ (x a ^ n a).order :=
      le_trans (by simpa using nsmul_le_nsmul_right (hx a) (n a)) (le_order_pow _)
    have hya : ((n a : ℕ) : ℕ∞) ≤ (y a ^ n a).order :=
      le_trans (by simpa using nsmul_le_nsmul_right (hy a) (n a)) (le_order_pow _)
    have hda := pow_sub_pow_order (x a) (y a) k (hxy a) (hx a) (hy a) (n a)
    refine ⟨?_, ?_, ?_⟩
    · push_cast at hP ⊢; exact le_trans (add_le_add hxa hP) le_order_mul
    · push_cast at hQ ⊢; exact le_trans (add_le_add hya hQ) le_order_mul
    · have e : x a ^ n a * ∏ i ∈ s, x i ^ n i - y a ^ n a * ∏ i ∈ s, y i ^ n i =
          (x a ^ n a - y a ^ n a) * ∏ i ∈ s, x i ^ n i +
            y a ^ n a * (∏ i ∈ s, x i ^ n i - ∏ i ∈ s, y i ^ n i) := by ring
      rw [e]
      refine le_trans ?_ (add_le_add min_order_le_add (le_refl (1 : ℕ∞)))
      rw [← min_add_add_right]
      refine le_min ?_ ?_
      · calc k + ((n a + ∑ i ∈ s, n i : ℕ) : ℕ∞) = (k + n a) + (∑ i ∈ s, n i : ℕ) := by push_cast; ring
          _ ≤ ((x a ^ n a - y a ^ n a).order + 1) + (∏ i ∈ s, x i ^ n i).order := by gcongr
          _ = ((x a ^ n a - y a ^ n a).order + (∏ i ∈ s, x i ^ n i).order) + 1 := by ring
          _ ≤ _ := by gcongr; exact le_order_mul
      · calc k + ((n a + ∑ i ∈ s, n i : ℕ) : ℕ∞) = (n a : ℕ∞) + (k + (∑ i ∈ s, n i : ℕ)) := by
              push_cast; ring
          _ ≤ (y a ^ n a).order + ((∏ i ∈ s, x i ^ n i - ∏ i ∈ s, y i ^ n i).order + 1) := by gcongr
          _ = ((y a ^ n a).order + (∏ i ∈ s, x i ^ n i - ∏ i ∈ s, y i ^ n i).order) + 1 := by ring
          _ ≤ _ := by gcongr; exact le_order_mul
end ReciprocityTheory.ChartRestriction.G.LF.InvFun
