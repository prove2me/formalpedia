-- Prove2me | solution 1 for LateralTheory.KummerTheory.IndPf.isMV_opens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:06.799939+00:00
-- url     : https://prove2.me/submissions/4d9e0fb3-de31-448e-bb9e-146827e68eaa

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_55.hex_f3.Def_Development_EtaleCohomology_KummerTheory_ISupFinSuccEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.IndPf
open LateralTheory.KummerTheory.ContCut
namespace LateralTheory.KummerTheory.IndPf
theorem _root_.solution {Y : Scheme.{0}} (U V : Y.Opens) (h : U ⊔ V = ⊤) :
    IsMV (Y.homOfLE inf_le_left) (Y.homOfLE inf_le_right) U.ι V.ι := by
  refine ⟨inferInstance, inferInstance, isPullback_opens_inf U V, fun x => ?_⟩
  rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
  have hx : x ∈ (U ⊔ V) := by rw [h]; trivial
  exact hx
end LateralTheory.KummerTheory.IndPf
