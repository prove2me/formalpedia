-- Prove2me | solution 1 for PaperI.isFracTriangleCover_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:50:20.181762+00:00
-- url     : https://prove2.me/submissions/68c87e3b-1cf5-40c0-88a9-c320b1e63105

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_a4.hex_69.Thm_PaperI_exists_mem_edgesIn
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace PaperI
theorem _root_.solution : IsFracTriangleCover G (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, fun t ht => ?_⟩
  obtain ⟨e, he⟩ := exists_mem_edgesIn G ht
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.one_le_cast]
  exact card_pos.mpr ⟨e, he⟩
end PaperI
