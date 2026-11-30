-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.le_natCard_of_list
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:08:56.870149+00:00
-- url     : https://prove2.me/submissions/6bc4cc54-54de-4058-b354-b750f7931446

module
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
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
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution {D : Type*} [Finite D] {P : D → Prop} (l : List D) (hl : l.Nodup)
    (hP : ∀ x ∈ l, P x) : l.length ≤ Nat.card {x // P x} := by
  classical
  have := Fintype.ofFinite D
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← List.toFinset_card_of_nodup hl]
  exact Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hP x (List.mem_toFinset.1 hx)
end LeanPool.K5MinorFreeChoosability
