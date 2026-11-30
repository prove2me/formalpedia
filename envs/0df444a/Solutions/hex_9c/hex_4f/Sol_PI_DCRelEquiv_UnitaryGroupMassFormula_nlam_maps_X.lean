-- Prove2me | solution 1 for PI.DCRelEquiv.UnitaryGroupMassFormula.nlam_maps_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:38:27.092812+00:00
-- url     : https://prove2.me/submissions/903fba3f-f1d1-48af-904b-b6da0ada2862

import Mathlib
import Definitions.hex_3a.hex_0e.Def_Formalism_PeriodIntegrals_DCRelEquiv
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Theorems.hex_df.hex_bb.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_Xflag_le_X
import Theorems.hex_41.hex_d5.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_e_mem_Xflag
import Theorems.hex_0e.hex_34.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_maps_Xflag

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
open PI PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
variable {Λ : Submodule (𝓞 E) S.V}
namespace PI.DCRelEquiv.UnitaryGroupMassFormula
theorem _root_.solution {F : LFlag S r T} {n : S.V ≃ₗ[E] S.V} (hn : n ∈ NLam Λ F) :
    ∀ x ∈ Xsp F, n x ∈ Xsp F := by
  have hle : Xsp F ≤ (Xsp F).comap (n : S.V →ₗ[E] S.V) := by
    show Submodule.span E (Set.range F.fl.e) ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Xflag_le_X F (i.1 + 1) (nlam_maps_Xflag hn i.1 _ (e_mem_Xflag F i))
  intro x hx
  exact hle hx
end PI.DCRelEquiv.UnitaryGroupMassFormula
