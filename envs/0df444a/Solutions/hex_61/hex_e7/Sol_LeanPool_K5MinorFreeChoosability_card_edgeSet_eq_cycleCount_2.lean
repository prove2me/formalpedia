-- Prove2me | solution 2 for LeanPool.K5MinorFreeChoosability.card_edgeSet_eq_cycleCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:06:34.338131+00:00
-- url     : https://prove2.me/submissions/ac423871-32ae-4700-954c-4d10b0e63a77

module
public import Definitions.hex_d5.hex_17.Def_LeanPool_K5MinorFreeChoosability_Planar_Hypermap
public import Definitions.hex_76.hex_99.Def_LeanPool_K5MinorFreeChoosability_Planar_Embedding
public import Theorems.hex_fd.hex_fc.Thm_LeanPool_K5MinorFreeChoosability_dartSymm_apply
public import Theorems.hex_ed.hex_40.Thm_LeanPool_K5MinorFreeChoosability_sameCycle_dartSymm_iff
attribute [local simp] LeanPool.K5MinorFreeChoosability.dartSymm_apply

set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} (G : SimpleGraph V)
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution : Nat.card G.edgeSet = cycleCount (dartSymm G) := by
  unfold cycleCount numClasses
  symm
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift (fun d : G.Dart => ⟨d.edge, d.edge_mem⟩)
    (fun a b h => ?_)) ⟨?_, ?_⟩)
  · have h' : SameCycle (dartSymm G) a b := h
    rw [sameCycle_dartSymm_iff] at h'
    rcases h' with rfl | rfl
    · rfl
    · simp
  · intro p q hpq
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    apply Quotient.sound
    change SameCycle _ _ _
    have : a.edge = b.edge := congrArg Subtype.val hpq
    rw [SimpleGraph.dart_edge_eq_iff] at this
    rw [sameCycle_dartSymm_iff]
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h x y =>
    exact ⟨Quotient.mk _ ⟨(x, y), he⟩, rfl⟩
end LeanPool.K5MinorFreeChoosability
