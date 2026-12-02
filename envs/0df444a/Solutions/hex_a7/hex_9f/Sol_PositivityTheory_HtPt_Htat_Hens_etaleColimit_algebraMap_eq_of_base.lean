-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.algebraMap_eq_of_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:40:12.901418+00:00
-- url     : https://prove2.me/submissions/21c64b32-5960-4bbc-858a-b9b57cd2fcfc

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
open PointedEtale
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
variable {R K}
namespace PositivityTheory.HtPt.Htat.Hens.etaleColimit
theorem _root_.solution : algebraMap R (etaleColimit R K) = of base := rfl
end PositivityTheory.HtPt.Htat.Hens.etaleColimit
