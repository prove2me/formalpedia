-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalRelRepFree.mem_XLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:21:34.348647+00:00
-- url     : https://prove2.me/submissions/3a78e350-2c48-4811-a712-6aadda8bb7f7

import Mathlib
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_ScalRelRepFree
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalRelRepFree
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V}
namespace PI.UnitaryGroupMassFormula.ScalRelRepFree
theorem _root_.solution {T₀ : E} {G : LFlag S r T₀} {v : S.V} : v ∈ XLam Λ G ↔ v ∈ Λ ∧ v ∈ Xsp G := by
  unfold XLam
  exact Iff.rfl
end PI.UnitaryGroupMassFormula.ScalRelRepFree
