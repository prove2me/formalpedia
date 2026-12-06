-- Prove2me | solution 1 for UpperTheory.V.Pa.mem_Bl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:29:00.770621+00:00
-- url     : https://prove2.me/submissions/87c36679-cce8-44df-b93d-eb8a52fcdf15

import Definitions.hex_e5.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_TaylorWilesObstructionBound
import Definitions.hex_a1.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_IsDualPair
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_MemLoc_InvCris_mem_range
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix UpperTheory.V.Alg UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.Pa
variable {R Γ M : Type} [CommRing R] [Group Γ] [AddCommGroup M] [Module R M] (ρ : Representation R Γ M)
namespace UpperTheory.V.Pa
theorem _root_.solution {z : Γ → M} : z ∈ Bl ρ ↔ ∃ m, ∀ g, z g = ρ g m - m := by
  rw [Bl, LinearMap.mem_range]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m, fun g => rfl⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, funext fun g => (hm g).symm⟩
end UpperTheory.V.Pa
