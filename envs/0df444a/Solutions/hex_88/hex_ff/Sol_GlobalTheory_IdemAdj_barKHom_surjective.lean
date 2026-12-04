-- Prove2me | solution 1 for GlobalTheory.IdemAdj.barKHom_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:12.881876+00:00
-- url     : https://prove2.me/submissions/112eadcb-50d5-471a-9d21-58894c55d686

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_53.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BarKHomSurjective
import Theorems.hex_4d.hex_1f.Thm_GlobalTheory_IdemAdj_barK_barK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.IdemAdj
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.IdemAdj
theorem _root_.solution : Function.Surjective (barKHom E a) := fun k => ⟨barK k, barK_barK k⟩
end GlobalTheory.IdemAdj
