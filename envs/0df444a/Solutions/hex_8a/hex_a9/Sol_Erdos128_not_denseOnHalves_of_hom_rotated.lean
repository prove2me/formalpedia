-- Prove2me | solution 1 for Erdos128.not_denseOnHalves_of_hom_rotated
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:50:34.717074+00:00
-- url     : https://prove2.me/submissions/007accc0-8a2e-43a6-89a5-4c76f5fd9461

import Mathlib
import Definitions.hex_ca.hex_8f.Def_E128_Blowup
import Theorems.hex_e6.hex_e2.Thm_Erdos128_not_denseOnHalves_of_hom_normalised

section
namespace Erdos128

open SimpleGraph Finset

/-- Rotation `x ↦ x - i` is an automorphism of `C₅`. -/
def rotIso (i : Fin 5) : cycleGraph 5 ≃g cycleGraph 5 where
  toEquiv := Equiv.subRight i
  map_rel_iff' {x y} := by
    simp only [Equiv.subRight_apply, cycleGraph_adj, sub_sub_sub_cancel_right]

/-- Reflection `x ↦ -x` is an automorphism of `C₅`. -/
def negIso : cycleGraph 5 ≃g cycleGraph 5 where
  toEquiv := Equiv.neg _
  map_rel_iff' {x y} := by
    simp only [Equiv.neg_apply, cycleGraph_adj, neg_sub_neg]
    exact or_comm

theorem classCard_comp {V : Type*} {G : SimpleGraph V}
    (f : G →g cycleGraph 5) (φ : cycleGraph 5 ≃g cycleGraph 5) (k : Fin 5) :
    classCard ((φ : cycleGraph 5 →g cycleGraph 5).comp f) k = classCard f (φ.symm k) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => φ.toEquiv.eq_symm_apply.symm)

end Erdos128
end

open Erdos128
open SimpleGraph Finset
theorem solution {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : G →g cycleGraph 5)
    (hmax : ∀ j, classCard f (j - 1) + classCard f (j + 1) ≤ classCard f (-1) + classCard f 1) :
    ¬ DenseOnHalves G := by
  by_cases hle : classCard f 1 ≤ classCard f (-1)
  · exact not_denseOnHalves_of_hom_normalised f hmax hle
  · set g := (negIso : cycleGraph 5 →g cycleGraph 5).comp f
    have hg : ∀ k, classCard g k = classCard f (-k) := fun k => classCard_comp f negIso k
    apply not_denseOnHalves_of_hom_normalised g
    · intro j
      rw [hg, hg, hg, hg, neg_neg, neg_sub', add_comm (classCard f _), neg_add', sub_neg_eq_add]
      exact add_comm (classCard f 1) _ ▸ hmax (-j)
    · rw [hg, hg, neg_neg]
      omega
