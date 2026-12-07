-- Prove2me | solution 1 for UpperTheory.V.B3.GenLe.map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:55:03.720298+00:00
-- url     : https://prove2.me/submissions/e96c7d53-467a-4796-b846-41da4e9ef8dc

import Mathlib
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_c2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ClPullApply
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_38.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_GenLeOfFintype
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Kum
open UpperTheory UpperTheory.V UpperTheory.V.B3
variable {Γ : Type} [Group Γ]
namespace UpperTheory.V.B3
namespace GenLe
theorem _root_.solution {Γ' : Type} [Group Γ'] {H : Subgroup Γ} {r : ℕ} (h : GenLe H r) (f : Γ →* Γ') : GenLe (H.map f) r := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨f ∘ x, by rw [MonoidHom.map_closure, Set.range_comp]⟩
end GenLe
end UpperTheory.V.B3
