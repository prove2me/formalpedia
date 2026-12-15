-- Prove2me | solution 1 for Erdos128.not_denseOnHalves_of_hom_cycleGraph
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:51:37.987368+00:00
-- url     : https://prove2.me/submissions/f963ff6c-fc0d-4818-96db-cc8b163cf558

import Mathlib
import Definitions.hex_ca.hex_8f.Def_E128_Blowup
import Theorems.hex_8a.hex_a9.Thm_Erdos128_not_denseOnHalves_of_hom_rotated

section
namespace Erdos128

open SimpleGraph Finset

/-- Rotation `x ↦ x - i` is an automorphism of `C₅`. -/
def rotIso (i : Fin 5) : cycleGraph 5 ≃g cycleGraph 5 where
  toEquiv := Equiv.subRight i
  map_rel_iff' {x y} := by
    simp only [Equiv.subRight_apply, cycleGraph_adj, sub_sub_sub_cancel_right]

theorem classCard_comp {V : Type*} {G : SimpleGraph V}
    (f : G →g cycleGraph 5) (φ : cycleGraph 5 ≃g cycleGraph 5) (k : Fin 5) :
    classCard ((φ : cycleGraph 5 →g cycleGraph 5).comp f) k = classCard f (φ.symm k) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => φ.toEquiv.eq_symm_apply.symm)

end Erdos128
end

open Erdos128
open SimpleGraph Finset
theorem solution {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : G →g cycleGraph 5) : ¬ DenseOnHalves G := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ
    (fun i : Fin 5 => classCard f (i - 1) + classCard f (i + 1)) univ_nonempty
  set g := ((rotIso i : cycleGraph 5 ≃g cycleGraph 5) : cycleGraph 5 →g cycleGraph 5).comp f
  have hg : ∀ k, classCard g k = classCard f (k + i) := fun k => classCard_comp f (rotIso i) k
  apply not_denseOnHalves_of_hom_rotated g
  intro j
  simp only [hg]
  have := hi (j + i) (mem_univ _)
  rwa [sub_add_eq_add_sub, add_right_comm j 1 i, neg_add_eq_sub, add_comm 1 i]
