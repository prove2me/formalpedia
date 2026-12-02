-- Prove2me | solution 1 for LateralTheory.E.IECompPf.et_cobase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:40:45.572154+00:00
-- url     : https://prove2.me/submissions/df2ca643-188b-4ec1-acb4-57e529aa5ac1

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_f0.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_IECompPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.IECompPf
open LateralTheory.E.t_E3Cut
namespace LateralTheory.E.IECompPf
theorem _root_.solution : Et.IsStableUnderCobaseChange :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff).2 RingHom.Etale.isStableUnderBaseChange
end LateralTheory.E.IECompPf
