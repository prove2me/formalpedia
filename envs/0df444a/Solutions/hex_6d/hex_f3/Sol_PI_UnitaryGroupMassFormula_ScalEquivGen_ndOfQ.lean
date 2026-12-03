-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.ndOfQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:07:07.400091+00:00
-- url     : https://prove2.me/submissions/5cdafe5f-1238-4f4d-b4e9-223545c10954

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_f6.hex_d9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_gram_matrix_nondegenerate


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
variable {Λ : Submodule (𝓞 E) S.V} {r k : ℕ} {T T' : E} {F : LFlag S r T}
  {F' F'' F''' : LFlag S r T'} {β γ : S.V ≃ₗ[E] S.V}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution (hΛ : Submodule.IsLattice E Λ) (hL : IsLift Λ F) (hL' : IsLift Λ F')
    (hG : Gval F F' ≠ 0) : ND Λ F F' :=
  PI.UnitaryGroupMassFormula.BetaLUniq.gram_matrix_nondegenerate S Λ F F' hΛ hL hL' hG
end PI.UnitaryGroupMassFormula.ScalEquivGen
