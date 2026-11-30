-- Prove2me | solution 1 for LateralTheory.E.trunc0Pf.trunc0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:46:23.433225+00:00
-- url     : https://prove2.me/submissions/6de61143-413d-47a7-ab5d-78987b1e6ab1

import Definitions.hex_a5.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_stupidPf
import Definitions.hex_ce.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_CochainComplexSingleFunctorZeroMapFZero
import Theorems.hex_25.hex_05.Thm_LateralTheory_E_trunc0Pf_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits ZeroObject
open LateralTheory LateralTheory.E LateralTheory.E.trunc0Pf
variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
namespace LateralTheory.E.trunc0Pf
theorem _root_.solution : LateralTheory.E.stupidPf.trunc0 := by
  intro R _ K L _ _ g
  exact ⟨eIso K, eIso L, nat g⟩
end LateralTheory.E.trunc0Pf
