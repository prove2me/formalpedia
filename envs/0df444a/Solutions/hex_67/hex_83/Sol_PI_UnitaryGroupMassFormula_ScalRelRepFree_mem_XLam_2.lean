-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.ScalRelRepFree.mem_XLam
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:02:45.175605+00:00
-- url     : https://prove2.me/submissions/cce7f50e-cc8f-4d40-8589-abb50cad0c3c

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
theorem solution {T₀ : E} {G : LFlag S r T₀} {v : S.V} : v ∈ XLam Λ G ↔ v ∈ Λ ∧ v ∈ Xsp G := by 
  exact Iff.rfl
