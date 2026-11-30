-- Prove2me | solution 1 for LateralTheory.E.LeafGlueProperPf.glued_affine_curve_stalks_integrally_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:17:12.311855+00:00
-- url     : https://prove2.me/submissions/6a3fc9c7-dcc1-40a0-b568-636540ac5211

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf
import Theorems.hex_65.hex_a9.Thm_LateralTheory_E_LeafGlueProperPf_normal_spec
import Theorems.hex_1a.hex_df.Thm_LateralTheory_E_LeafGlueProperPf_normal_of_openImm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueProperPf
namespace LateralTheory.E.LeafGlueProperPf
theorem _root_.solution : LeafGlueNormal := by
  intro Ω L _ _ _ A B u h G y
  haveI := G.hiA; haveI := G.hiB
  have hy : y ∈ Set.range G.iA.base ∪ Set.range G.iB.base := G.cover ▸ Set.mem_univ y
  rcases hy with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · haveI := h.2.2.2.2.2.1; exact normal_of_openImm G.iA z (normal_spec A z)
  · haveI := h.2.2.2.2.2.2.1; exact normal_of_openImm G.iB z (normal_spec B z)
end LateralTheory.E.LeafGlueProperPf
