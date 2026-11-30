-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalRelRepFree.nl_XLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:40:29.874625+00:00
-- url     : https://prove2.me/submissions/acfa09bb-c450-4db6-9afd-dae9cf80b737

import Mathlib
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_ScalRelRepFree
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
import Theorems.hex_07.hex_06.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_aut_mem
import Theorems.hex_67.hex_83.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_XLam
import Theorems.hex_83.hex_d3.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_nl_X_mem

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
variable {Λ : Submodule (𝓞 E) S.V} {T₀ : E} {G : LFlag S r T₀} {n : S.V ≃ₗ[E] S.V}
namespace PI.UnitaryGroupMassFormula.ScalRelRepFree
theorem _root_.solution (hn : n ∈ NLam Λ G) {v : S.V} (hv : v ∈ XLam Λ G) : n v ∈ XLam Λ G := by
  have hA : IsAutLam S Λ n := by
    unfold NLam at hn
    exact hn.1
  rw [mem_XLam] at hv ⊢
  exact ⟨aut_mem hA hv.1, nl_X_mem hn hv.2⟩
end PI.UnitaryGroupMassFormula.ScalRelRepFree
