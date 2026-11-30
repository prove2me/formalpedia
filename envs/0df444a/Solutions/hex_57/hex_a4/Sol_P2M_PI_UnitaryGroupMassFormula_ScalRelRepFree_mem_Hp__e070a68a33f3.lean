-- Prove2me | solution 1 for P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_Hp__e070a68a33f3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:57:47.48524+00:00
-- url     : https://prove2.me/submissions/77a8e600-6672-422d-8bfa-50d769cde277

import Mathlib
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
import Definitions.hex_67.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_IsScalarRefl
import Theorems.hex_1a.hex_36.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_UUE__ade721649306
import Theorems.hex_89.hex_ef.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_orth_transport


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
theorem _root_.solution (h : DC Λ F y y' n m) (w : S.V) : w ∈ Hp Λ F y' ↔ n.symm w ∈ Hp Λ F y := by
  unfold Hp
  exact orth_transport h.hn.1.1 (fun v => mem_UUE' (v := v) h) w
end PI.UnitaryGroupMassFormula.ScalRelRepFree
