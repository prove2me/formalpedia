-- Prove2me | solution 1 for SumsDifferences.GridClosedForm.grid_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:42:45.858828+00:00
-- url     : https://prove2.me/submissions/b0a1b89b-c8f0-438b-bb4d-c0ef254d808b

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Theorems.hex_a5.hex_9e.Thm_SumsDifferences_GridClosedForm_grid_closed_sym

set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm
namespace SumsDifferences.GridClosedForm
theorem _root_.solution (h : ℕ → ℕ → ℝ) (L S : ℝ)
    (hcx : ∀ i j, h (i + 2) j + h i j ≤ 2 * h (i + 1) j)
    (hcy : ∀ i j, h i (j + 2) + h i j ≤ 2 * h i (j + 1))
    (hmx : ∀ i j, h i j ≤ h (i + 1) j)
    (hmy : ∀ i j, h i j ≤ h i (j + 1))
    (hnn : ∀ i j, 0 ≤ h i j)
    (hlk : ∀ i j, L + h i j ≤ h (i + 1) j + h i (j + 1))
    (hs : h 1 1 ≤ S)
    (hstar : 22882 * L ≤ 5820 * S + 8694 * h 1 1 + 11645 * (h 1 0 + h 0 1)
      + 685 * (h 2 0 + h 0 2)) :
    (21512 * exp 1 + 3148) * L ≤ (37804 * exp 1 - 13144) * S := by
  set g : ℕ → ℕ → ℝ := fun i j => (h i j + h j i) / 2 with hg
  have key := grid_closed_sym (h := g) (L := L) (S := S)
    (fun i j => by simp only [hg]; ring)
    (fun i j => by simp only [hg]; linarith [hcx i j, hcy j i])
    (fun j => by simp only [hg]; linarith [hlk 0 j, hlk j 0])
    (by simp only [hg]; linarith)
    (by simp only [hg]; linarith)
    (fun i j => by simp only [hg]; linarith [hmx i j, hmy j i])
    (fun i j => by simp only [hg]; linarith [hnn i j, hnn j i])
  unfold Nin Lam kap at key
  linarith
end SumsDifferences.GridClosedForm
