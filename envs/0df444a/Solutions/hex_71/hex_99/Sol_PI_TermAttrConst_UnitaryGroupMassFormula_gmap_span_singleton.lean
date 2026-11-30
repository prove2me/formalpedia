-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gmap_span_singleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:26:32.028591+00:00
-- url     : https://prove2.me/submissions/4bd5725d-f027-4363-baa9-8a3ce0c1e832

import Mathlib
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
import Theorems.hex_0a.hex_7b.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_fO_apply
import Theorems.hex_1d.hex_3d.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gmap_eq_map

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (n : S.V ≃ₗ[E] S.V) (v : S.V) :
    Formalism.HermitianLatticesTheory.gmap n (Submodule.span (𝓞 E) {v}) = Submodule.span (𝓞 E) {n v} := by
  rw [gmap_eq_map, Submodule.map_span, Set.image_singleton, fO_apply]
end PI.TermAttrConst.UnitaryGroupMassFormula
