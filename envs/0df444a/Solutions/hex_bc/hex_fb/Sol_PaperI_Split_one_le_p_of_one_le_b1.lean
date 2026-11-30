-- Prove2me | solution 1 for PaperI.Split.one_le_p_of_one_le_b1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:57:35.779359+00:00
-- url     : https://prove2.me/submissions/ef187092-7d01-4d90-8f95-96856744d6f5

module
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution : 1 ≤ G.b1 → 1 ≤ G.p := by
  intro hb
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by simpa [Split.b1] using hb)
  rw [Finset.mem_filter] at hv
  have hne : (G.N v).Nonempty := Finset.card_pos.mp (by rw [hv.2]; norm_num)
  obtain ⟨x, _⟩ := hne
  have := x.isLt; omega
end PaperI.Split
