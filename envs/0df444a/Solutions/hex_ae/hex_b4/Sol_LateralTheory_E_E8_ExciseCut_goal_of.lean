-- Prove2me | solution 1 for LateralTheory.E.E8.ExciseCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:39:41.896145+00:00
-- url     : https://prove2.me/submissions/aa914e94-2fbb-492c-9a96-b4ef777cf0c0

import Definitions.hex_ad.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_CupUnitChernKummerLaws
import Definitions.hex_68.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_LeafExciseCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.ExciseCut
namespace LateralTheory.E.E8.ExciseCut
theorem _root_.solution (h1 : ExcisionRelationSquare) (h2 : LeafExciseLocal) : EtaleExcise := by
  intro base q _ X' X Z _ f _ ι _ hq U hU hiso n i
  exact h1 base q (pullback.fst f ι) ι (pullback.snd f ι) f pullback.condition hq i
    (fun A _ s hA m => h2 base q f ι hq U hU hiso A s hA i m) n
end LateralTheory.E.E8.ExciseCut
