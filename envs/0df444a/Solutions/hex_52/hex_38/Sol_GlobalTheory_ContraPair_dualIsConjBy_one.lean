-- Prove2me | solution 1 for GlobalTheory.ContraPair.dualIsConjBy_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:28:43.835779+00:00
-- url     : https://prove2.me/submissions/adfed8d7-3632-4a4a-b42a-65d9b22fd68e

import Mathlib
import Definitions.hex_05.hex_b3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousAdeleNorm_803c53859f43b0b6
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.ContraPair
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}
namespace GlobalTheory.ContraPair
theorem _root_.solution (π : CuspSub L a) : DualIsConjBy π 1 ↔ DualIsConj π := by
  rw [DualIsConjBy, inv_one, CuspSub.twist_one, DualIsConj]
end GlobalTheory.ContraPair
