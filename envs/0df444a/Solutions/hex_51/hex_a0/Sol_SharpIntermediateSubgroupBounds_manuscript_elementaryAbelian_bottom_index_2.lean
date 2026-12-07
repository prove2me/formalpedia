-- Prove2me | solution 2 for SharpIntermediateSubgroupBounds.manuscript_elementaryAbelian_bottom_index
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:45:19.300872+00:00
-- url     : https://prove2.me/submissions/01100596-253a-48c4-942f-86f469b6a675

import Definitions.hex_ae.hex_9a.Def_SharpIntermediateSubgroupBounds_Gaussian
import Definitions.hex_d5.hex_71.Def_SharpIntermediateSubgroupBounds_PrimePower
import Definitions.hex_6d.hex_2f.Def_SharpIntermediateSubgroupBounds_GroupMain
import Definitions.hex_1c.hex_38.Def_SharpIntermediateSubgroupBounds_Escape
import Definitions.hex_05.hex_99.Def_SharpIntermediateSubgroupBounds_Manuscript
set_option autoImplicit true
open SharpIntermediateSubgroupBounds
open Filter
noncomputable section
attribute [local instance] SharpIntermediateSubgroupBounds.manuscriptSubgroupIntervalFintype
theorem solution (p a : ℕ)
    [Fact p.Prime] :
    (⊥ : Subgroup (ElementaryAbelianGroup p (2 * a))).index = p ^ (2 * a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
