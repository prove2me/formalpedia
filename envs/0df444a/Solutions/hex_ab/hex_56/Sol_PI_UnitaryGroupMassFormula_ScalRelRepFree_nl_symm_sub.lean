-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalRelRepFree.nl_symm_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:10:18.867863+00:00
-- url     : https://prove2.me/submissions/f5e7e06a-fa09-40c9-ab2e-12fa670cdf1d

import Mathlib
import Definitions.hex_e4.hex_3d.Def_Formalism_PeriodIntegrals_ScalRelRepFree
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_42.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarRelationReflexive_MapMemSupThree
import Theorems.hex_4a.hex_22.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_orth__4528501dc737
import Theorems.hex_7b.hex_6a.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_isom_apply
import Theorems.hex_83.hex_d3.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_nl_X_mem
import Theorems.hex_71.hex_89.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_nl_orth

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
theorem _root_.solution (hn : n ∈ NLam Λ G) {v : S.V} (hv : v ∈ orth S (Xsp G)) : n.symm v - v ∈ Xsp G := by
  have hiso : n ∈ Formalism.HermitianLatticesTheory.isom S.hT := by
    unfold NLam at hn
    exact hn.1.1
  have hu : n.symm v ∈ orth S (Xsp G) := by
    rw [mem_orth'] at hv ⊢
    intro x hx
    rw [← isom_apply hiso, LinearEquiv.apply_symm_apply]
    exact hv _ (nl_X_mem hn hx)
  have h := nl_orth hn hu
  rw [LinearEquiv.apply_symm_apply] at h
  have h2 := neg_mem h
  rwa [neg_sub] at h2
end PI.UnitaryGroupMassFormula.ScalRelRepFree
