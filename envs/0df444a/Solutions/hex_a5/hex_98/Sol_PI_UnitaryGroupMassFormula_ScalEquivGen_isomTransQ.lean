-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.isomTransQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:37:51.919131+00:00
-- url     : https://prove2.me/submissions/abb049e2-6450-4046-a620-977ed2e44429

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe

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
variable {r : ℕ} {T' : E} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution {γ : S.V ≃ₗ[E] S.V} (h1 : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) (h2 : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) :
    β.trans γ ∈ Formalism.HermitianLatticesTheory.isom S.hT := by
  show ∀ x y, S.hT ((β.trans γ) x) ((β.trans γ) y) = S.hT x y
  intro x y
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h2 (β x) (β y), h1 x y]
end PI.UnitaryGroupMassFormula.ScalEquivGen
