-- Prove2me | solution 1 for LateralTheory.E.GlueRelPfCone.coneExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:58:36.985654+00:00
-- url     : https://prove2.me/submissions/9cdd91be-939a-4f96-81be-6a1e46984150

import Definitions.hex_ae.hex_41.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPf
import Definitions.hex_78.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPfCone
import Theorems.hex_7e.hex_10.Thm_LateralTheory_E_GlueRelPfCone_pre_pull_zero
import Theorems.hex_43.hex_8b.Thm_LateralTheory_E_GlueRelPfCone_range_of_pre_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC CochainComplex.HomComplex CochainComplex
open LateralTheory LateralTheory.E LateralTheory.E.GlueRelPfCone
namespace LateralTheory.E.GlueRelPfCone
theorem _root_.solution : LateralTheory.E.GlueRelPf.ConeExact := by
  intro R _ K L φ F m x
  exact ⟨range_of_pre_zero R φ F m x, by rintro ⟨b, rfl⟩; exact pre_pull_zero R φ F m b⟩
end LateralTheory.E.GlueRelPfCone
