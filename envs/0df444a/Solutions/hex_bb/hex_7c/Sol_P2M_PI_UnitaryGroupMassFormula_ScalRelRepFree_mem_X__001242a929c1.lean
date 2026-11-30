-- Prove2me | solution 1 for P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_X__001242a929c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:01:17.806855+00:00
-- url     : https://prove2.me/submissions/79e5c478-7cb7-4b11-937a-940972b86bf9

import Mathlib
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
import Definitions.hex_67.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_IsScalarRefl
import Theorems.hex_73.hex_87.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_Xflag_eq
import Theorems.hex_7c.hex_45.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_Xa_ge
import Theorems.hex_c6.hex_19.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_nl_symm_X_iff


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
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {F : LFlag S r T} {y y' : LFlag S r T'}
  {n m : S.V ≃ₗ[E] S.V}
namespace PI.UnitaryGroupMassFormula.ScalRelRepFree
theorem _root_.solution (h : DC Λ F y y' n m) {v : S.V} : v ∈ Xsp y' ↔ n.symm v ∈ Xsp y := by
  rw [← Xa_ge y' le_rfl, Xflag_eq h, Xa_ge y le_rfl, Submodule.mem_map_equiv, LinearEquiv.symm_trans_apply]
  exact nl_symm_X_iff h.hm
end PI.UnitaryGroupMassFormula.ScalRelRepFree
