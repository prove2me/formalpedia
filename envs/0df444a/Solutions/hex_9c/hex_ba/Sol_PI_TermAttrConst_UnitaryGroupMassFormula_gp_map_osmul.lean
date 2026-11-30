-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_map_osmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:29:31.169097+00:00
-- url     : https://prove2.me/submissions/2cde3cd2-16a5-4d87-9ffb-639851eaa868

import Mathlib
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (n : S.V ≃ₗ[E] S.V) (o : 𝓞 E) (v : S.V) : n (o • v) = o • n v := by
  rw [gp_osmul, gp_osmul, map_smul]
end PI.TermAttrConst.UnitaryGroupMassFormula
