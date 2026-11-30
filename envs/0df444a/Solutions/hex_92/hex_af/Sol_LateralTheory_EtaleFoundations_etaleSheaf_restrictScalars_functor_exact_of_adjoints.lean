-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etaleSheaf_restrictScalars_functor_exact_of_adjoints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:43:17.736938+00:00
-- url     : https://prove2.me/submissions/92b16a8c-fb6f-4f36-8fd8-e9b99aa2dd6c

import Definitions.hex_ef.hex_c0.Def_Development_EtaleCohomology_TateTwists_EtaleSheafRestrictScalarsResolutionHomExistsOfEx
import Definitions.hex_d8.hex_52.Def_Development_EtaleCohomology_TateTwists_EtaleSheafRestrictScalarsFunctorExactOfAdjoints
import Theorems.hex_32.hex_78.Thm_LateralTheory_EtaleFoundations_restr_isRightAdjoint
import Theorems.hex_aa.hex_2c.Thm_LateralTheory_EtaleFoundations_restr_isLeftAdjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : EtaleSheafRestrictScalarsFunctorExact := by
  intro R S _ _ φ
  have := restr_isRightAdjoint R S φ
  have := restr_isLeftAdjoint R S φ
  exact ⟨inferInstance, inferInstance⟩
end LateralTheory.EtaleFoundations
