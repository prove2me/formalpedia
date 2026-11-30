-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.four_le_card_face
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:23:00.851856+00:00
-- url     : https://prove2.me/submissions/834b02c0-1c7c-4deb-bae7-8fda08a6a992

module
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
public import Theorems.hex_57.hex_89.Thm_LeanPool_K5MinorFreeChoosability_le_natCard_of_list
public import Theorems.hex_da.hex_62.Thm_LeanPool_K5MinorFreeChoosability_facePerm_fst
public import Theorems.hex_c0.hex_eb.Thm_LeanPool_K5MinorFreeChoosability_face_ne_self
public import Theorems.hex_7d.hex_3d.Thm_LeanPool_K5MinorFreeChoosability_face_face_ne_self
public import Theorems.hex_d9.hex_e0.Thm_LeanPool_K5MinorFreeChoosability_RIn_refl
public import Theorems.hex_a7.hex_0f.Thm_LeanPool_K5MinorFreeChoosability_RIn_symm
public import Theorems.hex_fd.hex_fc.Thm_LeanPool_K5MinorFreeChoosability_dartSymm_apply
public import Theorems.hex_7b.hex_f8.Thm_LeanPool_K5MinorFreeChoosability_restrict_adj
attribute [local simp] LeanPool.K5MinorFreeChoosability.dartSymm_apply
attribute [local simp] LeanPool.K5MinorFreeChoosability.restrict_adj



set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} {G : SimpleGraph V}
variable {σ : Perm G.Dart} (hσ : IsRotationSystem G σ)
include hσ
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution [Finite V] (hdeg : ∀ v, 2 ≤ Nat.card {u // G.Adj v u})
    (side : V → Bool) (hside : ∀ u v, G.Adj u v → side u ≠ side v) (d : G.Dart) :
    4 ≤ Nat.card {e // SameCycle (σ * dartSymm G) d e} := by
  classical
  have := Fintype.ofFinite V
  set φ := σ * dartSymm G
  have hs : ∀ e : G.Dart, side (φ e).fst = !side e.fst := by
    intro e
    rw [facePerm_fst hσ]
    have := hside _ _ e.adj
    revert this
    cases side e.fst <;> cases side e.snd <;> simp
  have n1 : φ d ≠ d := face_ne_self hσ d
  have n2 : φ (φ d) ≠ d := face_face_ne_self hσ hdeg d
  have n3 : φ (φ (φ d)) ≠ d := by
    intro h
    have := hs (φ (φ d))
    rw [h, hs, hs] at this
    cases side d.fst <;> simp at this
  have m1 : φ (φ d) ≠ φ d := face_ne_self hσ (φ d)
  have m2 : φ (φ (φ d)) ≠ φ d := face_face_ne_self hσ hdeg (φ d)
  have m3 : φ (φ (φ d)) ≠ φ (φ d) := face_ne_self hσ (φ (φ d))
  refine le_natCard_of_list [d, φ d, φ (φ d), φ (φ (φ d))] ?_ ?_
  · simp [Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm m1, Ne.symm m2, Ne.symm m3]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact SameCycle.refl _ _
    · exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    · exact sameCycle_apply_right.2 (sameCycle_apply_right.2 (SameCycle.refl _ _))
    · exact sameCycle_apply_right.2 (sameCycle_apply_right.2
        (sameCycle_apply_right.2 (SameCycle.refl _ _)))
end LeanPool.K5MinorFreeChoosability
