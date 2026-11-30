-- Prove2me | solution 1 for SharpIntermediateSubgroupBounds.manuscript_elementaryAbelian_bottom_index_minFac
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T06:05:07.895609+00:00
-- url     : https://prove2.me/submissions/eee8deaa-4255-47c9-b88a-7db7dafcd52c

import Definitions.hex_ae.hex_9a.Def_SharpIntermediateSubgroupBounds_Gaussian
import Definitions.hex_d5.hex_71.Def_SharpIntermediateSubgroupBounds_PrimePower
import Definitions.hex_6d.hex_2f.Def_SharpIntermediateSubgroupBounds_GroupMain
import Definitions.hex_1c.hex_38.Def_SharpIntermediateSubgroupBounds_Escape
import Definitions.hex_05.hex_99.Def_SharpIntermediateSubgroupBounds_Manuscript
import Theorems.hex_51.hex_a0.Thm_SharpIntermediateSubgroupBounds_manuscript_elementaryAbelian_bottom_index

set_option autoImplicit true
open SharpIntermediateSubgroupBounds
open Filter
noncomputable section
attribute [local instance] SharpIntermediateSubgroupBounds.manuscriptSubgroupIntervalFintype
namespace SharpIntermediateSubgroupBounds
theorem _root_.solution (p a : ℕ)
    [Fact p.Prime] (ha : 0 < a) :
    (⊥ : Subgroup (ElementaryAbelianGroup p (2 * a))).index.minFac = p := by
  rw [manuscript_elementaryAbelian_bottom_index p a]
  exact (Fact.out : p.Prime).pow_minFac (by omega)
end SharpIntermediateSubgroupBounds
