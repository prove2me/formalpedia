-- Prove2me | solution 1 for AlonTarsi.four_le_card_face_of_two_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:22:46.817708+00:00
-- url     : https://prove2.me/submissions/338d4f22-8c66-4f8f-ac52-8956830fce50

module
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
public import Definitions.hex_b9.hex_22.Def_AlonTarsiLib_PlanarSparse
public import Theorems.hex_1a.hex_81.Thm_AlonTarsi_face_face_ne_self_of_two_le
public import Theorems.hex_d9.hex_e0.Thm_LeanPool_K5MinorFreeChoosability_RIn_refl
public import Theorems.hex_a7.hex_0f.Thm_LeanPool_K5MinorFreeChoosability_RIn_symm
public import Theorems.hex_fd.hex_fc.Thm_LeanPool_K5MinorFreeChoosability_dartSymm_apply
public import Theorems.hex_da.hex_62.Thm_LeanPool_K5MinorFreeChoosability_facePerm_fst
public import Theorems.hex_c0.hex_eb.Thm_LeanPool_K5MinorFreeChoosability_face_ne_self
public import Theorems.hex_57.hex_89.Thm_LeanPool_K5MinorFreeChoosability_le_natCard_of_list
public import Theorems.hex_7b.hex_f8.Thm_LeanPool_K5MinorFreeChoosability_restrict_adj
attribute [local simp] LeanPool.K5MinorFreeChoosability.dartSymm_apply
attribute [local simp] LeanPool.K5MinorFreeChoosability.restrict_adj



set_option autoImplicit true
@[expose] public section
public section
open Finset Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability
open AlonTarsi
variable {V : Type*}
variable {H : SimpleGraph V} {σ : Perm H.Dart} (hσ : IsRotationSystem H σ)
include hσ
namespace AlonTarsi
theorem _root_.solution [Finite V]
    (hdeg : ∀ v u, H.Adj v u → 2 ≤ Nat.card {w // H.Adj v w})
    (side : V → Bool) (hside : ∀ u v, H.Adj u v → side u ≠ side v) (d : H.Dart) :
    4 ≤ Nat.card {e // SameCycle (σ * dartSymm H) d e} := by
  classical
  have := Fintype.ofFinite V
  set φ := σ * dartSymm H
  have hs : ∀ e : H.Dart, side (φ e).fst = !side e.fst := by
    intro e
    rw [facePerm_fst hσ]
    have := hside _ _ e.adj
    revert this
    cases side e.fst <;> cases side e.snd <;> simp
  have n1 : φ d ≠ d := face_ne_self hσ d
  have n2 : φ (φ d) ≠ d := face_face_ne_self_of_two_le hσ hdeg d
  have n3 : φ (φ (φ d)) ≠ d := by
    intro h
    have := hs (φ (φ d))
    rw [h, hs, hs] at this
    cases side d.fst <;> simp at this
  have m1 : φ (φ d) ≠ φ d := face_ne_self hσ (φ d)
  have m2 : φ (φ (φ d)) ≠ φ d := face_face_ne_self_of_two_le hσ hdeg (φ d)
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
end AlonTarsi
