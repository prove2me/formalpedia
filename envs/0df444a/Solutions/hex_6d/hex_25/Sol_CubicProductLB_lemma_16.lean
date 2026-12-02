-- Prove2me | solution 1 for CubicProductLB.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:58:19.768803+00:00
-- url     : https://prove2.me/submissions/6add015f-42af-4954-aa59-ad581e88cb77

import Mathlib
import Definitions.hex_ef.hex_f4.Def_CubicProductLB_IsTwoSimple
import Definitions.hex_c9.hex_cd.Def_CubicProductLB_IsMultilinearRep
import Definitions.hex_03.hex_b5.Def_CubicProductLB_targetBit

section
namespace Q662.Dev.Easy
open CubicProductLB

theorem sum_ind (M : ℕ) (S : Finset (Fin M)) :
    ∑ y : Fin M → Bool, ∏ j ∈ S, (if y j then (1 : ZMod 2) else 0) =
      if S = Finset.univ then 1 else 0 := by
  have h1 : ∀ y : Fin M → Bool, ∏ j ∈ S, (if y j then (1 : ZMod 2) else 0) =
      ∏ j, (if j ∈ S then (if y j then (1 : ZMod 2) else 0) else 1) := by
    intro y
    rw [Finset.prod_ite_mem]; simp
  simp_rw [h1]
  have := Finset.prod_univ_sum (fun _ : Fin M => (Finset.univ : Finset Bool))
    (fun j b => if j ∈ S then (if b then (1 : ZMod 2) else 0) else 1)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  have h2 : ∀ j : Fin M, ∑ b : Bool, (if j ∈ S then (if b then (1 : ZMod 2) else 0) else 1)
      = if j ∈ S then 1 else 0 := by
    intro j; by_cases h : j ∈ S <;> simp [h]; decide
  simp_rw [h2]
  by_cases hS : S = Finset.univ
  · subst hS; simp
  · obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
      by_contra hh; simp only [not_exists, not_not] at hh; exact hS (Finset.eq_univ_iff_forall.mpr hh)
    rw [if_neg hS]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem full_coeff {M : ℕ} (g : (Fin M → Bool) → ZMod 2) (c : Finset (Fin M) → ZMod 2)
    (hc : IsMultilinearRep g c) : c Finset.univ = ∑ y : Fin M → Bool, g y := by
  have : ∑ y : Fin M → Bool, g y = ∑ y : Fin M → Bool, ∑ S : Finset (Fin M),
      c S * ∏ j ∈ S, (if y j then (1 : ZMod 2) else 0) :=
    Finset.sum_congr rfl fun y _ => hc y
  rw [this, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_ind]
  simp

theorem sum_two_simple {M : ℕ} (g : (Fin M → Bool) → ZMod 2) (hg : IsTwoSimple g) :
    ∑ y, g y = 0 := by
  obtain ⟨s, gs, js, hsum, hinv⟩ := hg
  simp_rw [hsum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro q _
  have h2 : ∀ y : Fin M → Bool, gs q (Function.update y (js q) (!(y (js q)))) = gs q y := fun y => by
    rw [hinv]
  refine Finset.sum_involution (fun y _ => Function.update y (js q) (!(y (js q)))) ?_ ?_ ?_ ?_
  · intro y _; rw [h2]; exact CharTwo.add_self_eq_zero _
  · intro y _ _ h
    have := congrFun h (js q); simp at this
  · intro y _; exact Finset.mem_univ _
  · intro y _; ext i; by_cases h : i = js q <;> simp [h]


theorem chk_lemma_16 {M : ℕ} (g : (Fin M → Bool) → ZMod 2) (hg : IsTwoSimple g)
    (c : Finset (Fin M) → ZMod 2) (hc : IsMultilinearRep g c) : c Finset.univ = 0 := by
  rw [full_coeff g c hc]; exact sum_two_simple g hg

end Q662.Dev.Easy
end

theorem solution : type_of% @Q662.Dev.Easy.chk_lemma_16 := @Q662.Dev.Easy.chk_lemma_16
