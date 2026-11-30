-- Prove2me | solution 1 for Formalism.L2.SG.Pf.mem_localization_gSmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:47:34.241149+00:00
-- url     : https://prove2.me/submissions/bb40885b-c8b1-4694-b7f2-d2c3b83c9576

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {P : Ideal (𝓞 E)} [P.IsPrime] {g : ℕ} {Λ : Submodule (𝓞 E) S.V} {v : S.V}
    (h : v ∈ Formalism.HermitianLatticesTheory.localization₂ P (Ideal.span {(g : 𝓞 E)} • Λ)) :
    ∃ s ∈ P.primeCompl, s • v ∈ Ideal.span {(g : 𝓞 E)} • Λ := h
end Formalism.L2.SG.Pf
