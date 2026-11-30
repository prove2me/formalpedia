-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.pairSymmQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:06:58.3288+00:00
-- url     : https://prove2.me/submissions/4d9ca174-f84f-49da-8d2d-07b5a9bd6083

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_ad.hex_1f.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_XflagSymmQ
import Theorems.hex_a2.hex_0c.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_autSymmQ
import Theorems.hex_d0.hex_c4.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_iotaSymmQ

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalEquivGen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r g : ℕ} {T T' : E} {F : LFlag S r T}
  {F' F'' F''' : LFlag S r T'} {β γ : S.V ≃ₗ[E] S.V}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution (hP : IsPair Λ F F' F'' β g) : IsPair Λ F F'' F' β.symm g :=
  ⟨autSymmQ hP.1, XflagSymmQ hP.2.1, by rw [← hP.2.2.1, LinearEquiv.symm_apply_apply],
    iotaSymmQ hP.1 hP.2.1 hP.2.2.2⟩
end PI.UnitaryGroupMassFormula.ScalEquivGen
