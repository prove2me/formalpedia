-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.iM_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:47:16.34232+00:00
-- url     : https://prove2.me/submissions/bd5fb3d4-ce94-4bd3-8024-f43e215f59b7

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_5d.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_FrameExistence_FrameHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
open PositivityTheory.Rg.Cz
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution (X Y : Matrix (Fin a) (Fin a) (Cinf E)) : iM (X - Y) = iM X - iM Y := smul_sub _ _ _
end PositivityTheory.Rg.Cz.J
