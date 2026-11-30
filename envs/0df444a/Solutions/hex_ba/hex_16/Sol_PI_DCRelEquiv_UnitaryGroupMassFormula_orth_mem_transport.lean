-- Prove2me | solution 1 for PI.DCRelEquiv.UnitaryGroupMassFormula.orth_mem_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:38:34.944588+00:00
-- url     : https://prove2.me/submissions/d7fff8b5-8860-49a9-aa0a-53297ee18277

import Mathlib
import Definitions.hex_3a.hex_0e.Def_Formalism_PeriodIntegrals_DCRelEquiv
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Theorems.hex_1d.hex_24.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_mem_orth_iff
import Theorems.hex_b3.hex_9e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_isom_app
import Theorems.hex_f1.hex_0a.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_Xsp_mem_transport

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
theorem _root_.solution {F₁ F₂ : LFlag S r T} {g : S.V ≃ₗ[E] S.V}
    (hfr : ∀ a, frame F₂ a = g (frame F₁ a)) (hg : g ∈ Formalism.HermitianLatticesTheory.isom S.hT) (v : S.V) :
    v ∈ orth S (Xsp F₂) ↔ g.symm v ∈ orth S (Xsp F₁) := by
  rw [mem_orth_iff, mem_orth_iff]
  constructor
  · intro h w hw
    rw [← isom_app hg w (g.symm v), LinearEquiv.apply_symm_apply]
    apply h
    rw [Xsp_mem_transport hfr, LinearEquiv.symm_apply_apply]
    exact hw
  · intro h x hx
    have hx' := (Xsp_mem_transport hfr x).mp hx
    have h1 := h _ hx'
    rw [← isom_app hg (g.symm x) (g.symm v), LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply] at h1
    exact h1
end PI.DCRelEquiv.UnitaryGroupMassFormula
