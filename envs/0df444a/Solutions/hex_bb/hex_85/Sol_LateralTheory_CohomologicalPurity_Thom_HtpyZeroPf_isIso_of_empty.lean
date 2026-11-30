-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf.isIso_of_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:42:01.383149+00:00
-- url     : https://prove2.me/submissions/0b29e1ed-5a7c-41bf-96fd-fae8b159156b

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_95.hex_80.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyZeroPf
import Theorems.hex_b4.hex_fc.Thm_LateralTheory_CohomologicalPurity_Thom_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf
namespace LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) [IsEmpty X] [IsEmpty Y] : IsIso f :=
  ⟨⟨isInitialOfIsEmpty.to X, isInitialOfIsEmpty.hom_ext _ _, isInitialOfIsEmpty.hom_ext _ _⟩⟩
end LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf
