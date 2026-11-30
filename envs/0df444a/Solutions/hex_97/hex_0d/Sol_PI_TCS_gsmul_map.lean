-- Prove2me | solution 1 for PI.TCS.gsmul_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:29:24.564326+00:00
-- url     : https://prove2.me/submissions/23752a0c-1c34-417c-9169-791b42492ad3

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP
import Theorems.hex_83.hex_39.Thm_PI_TCS_lin_osmul
import Theorems.hex_93.hex_fc.Thm_PI_TCS_mem_gsmul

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
open PI PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.TCS
theorem _root_.solution {G : 𝓞 E} {Λ : Submodule (𝓞 E) S.V} (β : S.V ≃ₗ[E] S.V) (hβ : ∀ y ∈ Λ, β y ∈ Λ) :
    ∀ y ∈ Ideal.span {G} • Λ, β y ∈ Ideal.span {G} • Λ := by
  intro y hy
  obtain ⟨w, hw, rfl⟩ := mem_gsmul.mp hy
  exact mem_gsmul.mpr ⟨β w, hβ w hw, (lin_osmul β G w).symm⟩
end PI.TCS
