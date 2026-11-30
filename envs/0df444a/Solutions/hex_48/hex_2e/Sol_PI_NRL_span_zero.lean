-- Prove2me | solution 1 for PI.NRL.span_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:10:37.825069+00:00
-- url     : https://prove2.me/submissions/72b68bd3-8882-4b74-839e-19bebf738009

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_13.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_TvMapApply
import Definitions.hex_04.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ExistsMulEqOneAddSmulOfRowsGe
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct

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
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace PI.NRL
theorem _root_.solution {s : Set S.V} {φ : S.V →ₗ[E] E} (h : ∀ y ∈ s, φ y = 0) {x : S.V}
    (hx : x ∈ Submodule.span E s) : φ x = 0 := by
  have hle : Submodule.span E s ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr fun y hy => LinearMap.mem_ker.mpr (h y hy)
  exact LinearMap.mem_ker.mp (hle hx)
end PI.NRL
