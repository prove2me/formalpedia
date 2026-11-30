-- Prove2me | solution 1 for LateralTheory.KummerTheory.AdicDeg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:23:46.763113+00:00
-- url     : https://prove2.me/submissions/e5efd511-efc1-43ed-b772-6a584c6a2d77

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_8d.hex_fc.Def_Development_EtaleCohomology_KummerTheory_AdicDegPf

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
open scoped TensorProduct
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution (h1 : AdicLim) (h2 : AdicAlg) : AdicDeg := by
  intro hA l _ E i hB hF n
  obtain ⟨hfin, hker, M, hM, hcok⟩ := h1 hA l E i hB hF n
  exact h2 l E n i hfin hker M hM hcok
end LateralTheory.KummerTheory
