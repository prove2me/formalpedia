-- Prove2me | solution 1 for SharpIntermediateSubgroupBounds.manuscript_sharpConstant_le_of_elementaryAbelian_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T06:05:08.983303+00:00
-- url     : https://prove2.me/submissions/f5d810b5-e763-4d79-8ff9-5dc5a3c4cd91

import Definitions.hex_ae.hex_9a.Def_SharpIntermediateSubgroupBounds_Gaussian
import Definitions.hex_d5.hex_71.Def_SharpIntermediateSubgroupBounds_PrimePower
import Definitions.hex_6d.hex_2f.Def_SharpIntermediateSubgroupBounds_GroupMain
import Definitions.hex_1c.hex_38.Def_SharpIntermediateSubgroupBounds_Escape
import Definitions.hex_05.hex_99.Def_SharpIntermediateSubgroupBounds_Manuscript
import Theorems.hex_37.hex_cc.Thm_SharpIntermediateSubgroupBounds_manuscript_elementaryAbelian_interval_card_eq
import Theorems.hex_16.hex_a6.Thm_SharpIntermediateSubgroupBounds_BranchingTree_branchProduct_zero
import Theorems.hex_c3.hex_bc.Thm_SharpIntermediateSubgroupBounds_escapeBranchProduct_cons
import Theorems.hex_ba.hex_9f.Thm_SharpIntermediateSubgroupBounds_natFloor_indexLog
import Theorems.hex_75.hex_6b.Thm_SharpIntermediateSubgroupBounds_sharpConstant_le_of_even_rank_bound
attribute [local simp] SharpIntermediateSubgroupBounds.BranchingTree.branchProduct_zero
attribute [local simp] SharpIntermediateSubgroupBounds.escapeBranchProduct_cons
attribute [local simp] SharpIntermediateSubgroupBounds.natFloor_indexLog



set_option autoImplicit true
open SharpIntermediateSubgroupBounds
open Filter
noncomputable section
attribute [local instance] SharpIntermediateSubgroupBounds.manuscriptSubgroupIntervalFintype
namespace SharpIntermediateSubgroupBounds
theorem _root_.solution
    {p : ℕ} [Fact p.Prime] {C : ℝ}
    (hC : ∀ a : ℕ,
      (p : ℝ)⁻¹ ^ (a * a) *
        (Fintype.card (elementaryAbelianInterval p (2 * a)) : ℝ) ≤ C) :
    sharpConstant (p : ℝ) ≤ C := by
  apply sharpConstant_le_of_even_rank_bound (Fact.out : p.Prime).two_le
  intro a
  simpa only [manuscript_elementaryAbelian_interval_card_eq] using hC a
end SharpIntermediateSubgroupBounds
