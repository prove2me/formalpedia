-- Prove2me | solution 1 for GlobalTheory.CovDom.ModelIso.star_frS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:09:16.568129+00:00
-- url     : https://prove2.me/submissions/88b077cb-1ba2-4bc8-a25f-e17d2414f5ba

import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_db.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTransportIsometryFrameAdapted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CovDom GlobalTheory.CovDom.ModelIso
variable {D : D7} (X : HidaSetting D)
namespace GlobalTheory.CovDom.ModelIso
theorem _root_.solution : star (frS D) = frS D := by
  unfold frS; exact Complex.conj_ofReal _
end GlobalTheory.CovDom.ModelIso
