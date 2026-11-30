-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalRelRepFree.xplus_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:21:50.981503+00:00
-- url     : https://prove2.me/submissions/c442d3ff-8944-4d79-a5cd-7f68701f0189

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
namespace PI.UnitaryGroupMassFormula.ScalRelRepFree
theorem _root_.solution {T₀ T₁ : E} {A : LFlag S r T₀} {B : LFlag S r T₁} (φ : S.V →ₗ[E] S.V)
    (hX : ∀ v ∈ Xsp A, φ v ∈ Xsp B) (hz : φ A.fl.z - B.fl.z ∈ Xsp B) {v : S.V} (hv : v ∈ Xplus A) :
    φ v ∈ Xplus B := by
  have hXp : ∀ {T₂ : E} (G : LFlag S r T₂), Xplus G = Xsp G ⊔ E ∙ G.fl.z := by
    intro T₂ G
    unfold Xplus Xsp
    first
    | rfl
    | exact le_antisymm (sInf_le ⟨le_sup_left, le_sup_right⟩)
        (le_sInf fun x hx => sup_le hx.1 hx.2)
  rw [hXp] at hv ⊢
  obtain ⟨x, hx, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_add, map_smul]
  have hB : φ A.fl.z ∈ Xsp B ⊔ E ∙ B.fl.z := by
    rw [← sub_add_cancel (φ A.fl.z) B.fl.z]
    exact add_mem (Submodule.mem_sup_left hz)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  exact add_mem (Submodule.mem_sup_left (hX x hx)) (Submodule.smul_mem _ c hB)
end PI.UnitaryGroupMassFormula.ScalRelRepFree
