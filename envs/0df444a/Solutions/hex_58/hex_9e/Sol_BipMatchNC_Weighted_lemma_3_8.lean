-- Prove2me | solution 1 for BipMatchNC.Weighted.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T15:08:19.236613+00:00
-- url     : https://prove2.me/submissions/cb9e4979-74ad-4bac-b1a7-65bf2b9eb991

import Definitions.hex_45.hex_9c.Def_BipMatchNC_Weighted_Bipartite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace BipMatchNC.Weighted

theorem _root_.solution {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : L → R → Bool) (w : L → R → ℕ) (y : L → ℝ) (z : R → ℝ)
    (hfeas : IsBalancedDualFeasible E w y z)
    (e : L ≃ R) (htight : ∀ u, IsTight E w y z u (e u)) :
    (IsPerfectMatchingOn E e ∧
        ∀ e' : L ≃ R, IsPerfectMatchingOn E e' → matchingWeight w e' ≤ matchingWeight w e) ∧
      (matchingWeight w e : ℝ) = dualValue y z ∧
      (∀ (y' : L → ℝ) (z' : R → ℝ), IsBalancedDualFeasible E w y' z' →
        dualValue y z ≤ dualValue y' z') ∧
      ∀ e' : L ≃ R, IsPerfectMatchingOn E e' →
        (∀ e'' : L ≃ R, IsPerfectMatchingOn E e'' → matchingWeight w e'' ≤ matchingWeight w e') →
        ∀ u, IsTight E w y z u (e' u) := by
  classical
  have hs (f : L ≃ R) (yl : L → ℝ) (zr : R → ℝ) :
      (∑ u, (yl u + zr (f u))) = dualValue yl zr := by
    rw [Finset.sum_add_distrib, dualValue, Equiv.sum_comp f]
  have hw (f : L ≃ R) : (matchingWeight w f : ℝ) = ∑ u, (w u (f u) : ℝ) := by
    simp [matchingWeight]
  have hweak (f : L ≃ R) (hf : IsPerfectMatchingOn E f) (yl : L → ℝ) (zr : R → ℝ)
      (hdual : IsBalancedDualFeasible E w yl zr) : (matchingWeight w f : ℝ) ≤ dualValue yl zr := by
    rw [hw, ← hs f yl zr]
    exact Finset.sum_le_sum fun u _ => hdual u (f u) (hf u)
  have he : IsPerfectMatchingOn E e := fun u => (htight u).1
  have heq : (matchingWeight w e : ℝ) = dualValue y z := by
    rw [hw, ← hs e y z]
    exact Finset.sum_congr rfl fun u _ => (htight u).2.symm
  have hopt (f : L ≃ R) (hf : IsPerfectMatchingOn E f) : matchingWeight w f ≤ matchingWeight w e := by
    have h := hweak f hf y z hfeas
    rw [← heq] at h
    exact_mod_cast h
  refine ⟨⟨he, hopt⟩, heq, ?_, ?_⟩
  · intro yl zr hdual
    exact heq ▸ hweak e he yl zr hdual
  · intro f hf hfopt u
    have hsame : matchingWeight w f = matchingWeight w e :=
      le_antisymm (hopt f hf) (hfopt e he)
    let gap (x : L) := y x + z (f x) - (w x (f x) : ℝ)
    have hnonneg (x : L) : 0 ≤ gap x := sub_nonneg.mpr (hfeas x (f x) (hf x))
    have hzero : (∑ x, gap x) = 0 := by
      simp only [gap, Finset.sum_sub_distrib]
      rw [hs f y z, ← hw f, hsame, heq, sub_self]
    have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnonneg x)).mp hzero u (Finset.mem_univ u)
    exact ⟨hf u, sub_eq_zero.mp hu⟩


end BipMatchNC.Weighted
