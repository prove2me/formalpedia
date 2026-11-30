-- Prove2me | solution 1 for P2M_PI_TCS_localization_map__4ddcdf43ee91
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:40.478986+00:00
-- url     : https://prove2.me/submissions/30d78828-0a68-48cb-974f-2e1826487d8f

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP
import Theorems.hex_a4.hex_fb.Thm_PI_TCS_mem_locP
import Theorems.hex_83.hex_39.Thm_PI_TCS_lin_osmul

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
theorem _root_.solution {p : Ideal (𝓞 E)} [p.IsPrime] {L : Submodule (𝓞 E) S.V} (β : S.V ≃ₗ[E] S.V)
    (hβ : ∀ y ∈ L, β y ∈ L) {v : S.V} (hv : v ∈ Formalism.HermitianLatticesTheory.localization₂ p L) : β v ∈ Formalism.HermitianLatticesTheory.localization₂ p L := by
  obtain ⟨s, hs, hv⟩ := mem_locP.mp hv
  exact mem_locP.mpr ⟨s, hs, by rw [← lin_osmul]; exact hβ _ hv⟩
end PI.TCS
