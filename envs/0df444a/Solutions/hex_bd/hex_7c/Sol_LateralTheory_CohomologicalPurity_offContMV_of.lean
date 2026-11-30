-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.offContMV_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:45:32.943148+00:00
-- url     : https://prove2.me/submissions/0d1902ea-544e-4e32-8691-8d7101963201

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf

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
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (hE : OffExcMV) (hC : OffChaseMV) : OffContMV := by
  intro a1 bd ex q A B _ _ φ I1 I2 hq J _ _ D s t hc he i h1 h2 h12 n
  exact hC bd (fun q X U V => hE a1 ex q X U V) q φ I1 I2 hq J D s t hc he i h1 h2 h12 n
end LateralTheory.CohomologicalPurity
