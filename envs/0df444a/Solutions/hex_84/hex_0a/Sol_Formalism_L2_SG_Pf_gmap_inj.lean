-- Prove2me | solution 1 for Formalism.L2.SG.Pf.gmap_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:31:12.712707+00:00
-- url     : https://prove2.me/submissions/6d49a875-2bff-42a7-a14d-62ef3011ce52

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_22.hex_48.Thm_Formalism_L2_SG_Pf_gmap_apply_mem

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
variable (β : S.V ≃ₗ[E] S.V)
namespace Formalism.L2.SG.Pf
theorem _root_.solution {A B : Submodule (𝓞 E) S.V} : Formalism.HermitianLatticesTheory.gmap β A = Formalism.HermitianLatticesTheory.gmap β B ↔ A = B := by
  constructor
  · intro h
    ext x
    rw [← gmap_apply_mem β A, ← gmap_apply_mem β B, h]
  · rintro rfl; rfl
end Formalism.L2.SG.Pf
