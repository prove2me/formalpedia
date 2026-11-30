-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.fwdMemQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:25:07.779836+00:00
-- url     : https://prove2.me/submissions/18af1318-57ca-408a-97d9-05cec7c22871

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
variable {Λ : Submodule (𝓞 E) S.V}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution (h : IsAutLam S Λ β) {x : S.V} (hx : x ∈ Λ) : β x ∈ Λ := by
  have h2 := h.2
  unfold Formalism.HermitianLatticesTheory.gmap at h2
  rw [← h2]
  exact Submodule.mem_map_of_mem hx
end PI.UnitaryGroupMassFormula.ScalEquivGen
