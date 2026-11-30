-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coe_subringCongr_8b7dd9859e10
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:20.404913+00:00
-- url     : https://prove2.me/submissions/1e3fbef4-dc75-4df5-bd30-22eab5e32978

import Mathlib
import Definitions.hex_7b.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsFurther
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_1b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionSame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts SameModel modVec resImage ResField)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {R : Type*} [Ring R] {s t : Subring R} (h : s = t) (x : s) :
    ((RingEquiv.subringCongr h x : t) : R) = x :=
  rfl
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
