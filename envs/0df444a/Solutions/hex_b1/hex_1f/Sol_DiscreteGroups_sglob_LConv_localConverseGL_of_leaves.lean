-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.localConverseGL_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:09:13.802729+00:00
-- url     : https://prove2.me/submissions/d7fded7c-d0c1-40b3-8d10-a9ef07367503

import Mathlib
import Definitions.hex_dc.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalConverseGL_414189254d607d2a
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution (h1 : CuspGen) (h2 : KirBump) (h3 : BigCell) (h4 : ExtremeExists)
    (h5 : ExtremeIrred) (h6 : SepOfExtreme) (h7 : CommBound) (h8 : UnifOfComm) (h9 : AltIdentity)
    (h10 : FiniteOfAlt) (h11 : UnitOfUnif) (h12 : Glue) : GlobalTheory.Published.LocalConverseGL :=
  h12 h1 h2 h3 (h6 h4 h5 (h11 h9 h10 (h8 h7)))
end DiscreteGroups.sglob.LConv
