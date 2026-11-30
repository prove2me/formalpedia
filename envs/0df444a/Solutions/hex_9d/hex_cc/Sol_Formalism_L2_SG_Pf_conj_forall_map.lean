-- Prove2me | solution 1 for Formalism.L2.SG.Pf.conj_forall_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:51:51.762126+00:00
-- url     : https://prove2.me/submissions/1fed82a8-db33-4138-8761-1ce6a4dfd9c7

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_3d.hex_d9.Thm_Formalism_L2_SG_Pf_conj_apply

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (n : S.V ≃ₗ[E] S.V) (U W : Submodule E S.V) :
    (∀ x ∈ U.map (β : S.V →ₗ[E] S.V), (β * n * β⁻¹) x - x ∈ W.map (β : S.V →ₗ[E] S.V)) ↔
      ∀ y ∈ U, n y - y ∈ W := by
  constructor
  · intro h y hy
    have := h (β y) (Submodule.mem_map_of_mem hy)
    rw [conj_apply, LinearEquiv.symm_apply_apply, ← map_sub, Submodule.mem_map_equiv,
      LinearEquiv.symm_apply_apply] at this
    exact this
  · intro h x hx
    rw [Submodule.mem_map_equiv] at hx
    rw [conj_apply, Submodule.mem_map_equiv, map_sub, LinearEquiv.symm_apply_apply]
    exact h _ hx
end Formalism.L2.SG.Pf
