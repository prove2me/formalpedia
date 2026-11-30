-- Prove2me | solution 1 for LateralTheory.E.HZeroPf.connected_of_AICSch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:49:10.514741+00:00
-- url     : https://prove2.me/submissions/1aeb9224-7d22-4e67-946d-d869ab23bcfa

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_53.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_HZeroPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.HZeroPf
open LateralTheory.E.t_E2Cut
namespace LateralTheory.E.HZeroPf
theorem _root_.solution {X : Scheme.{0}} (h : AICSch X) : ConnectedSpace X := by
  have := h.1
  infer_instance
end LateralTheory.E.HZeroPf
