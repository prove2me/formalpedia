-- Prove2me | solution 1 for PaperI.Split.residualCover_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:43:58.068708+00:00
-- url     : https://prove2.me/submissions/7422bbcb-cb71-4648-bdc6-e3356bad5cc6

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution : ResidualCover G (fun _ => 1) := by
  set_option backward.isDefEq.respectTransparency false in
  constructor <;> norm_num;
  intro a b c hab hbc; use ⟨ ( a, b ), hab ⟩ ; simp +decide [ Split.edgeMem ] ;
end PaperI.Split
