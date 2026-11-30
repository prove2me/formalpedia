-- Prove2me | solution 1 for DualFramesAlt.SatDVR.finrank_span_le_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:11:45.776516+00:00
-- url     : https://prove2.me/submissions/51ab9d5d-1bb7-45d3-959b-9b288273049d

import Mathlib
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.SatDVR
variable {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  {r : ℕ}
variable [IsPrincipalIdealRing O]
namespace DualFramesAlt.SatDVR
theorem _root_.solution (N : Submodule O (Fin r → O)) :
    Module.finrank K (Submodule.span K (toK O K r '' (N : Set _))) ≤ Module.finrank O N := by
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun O (Fin r)) N
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hsp : Submodule.span K (toK O K r '' (N : Set _)) =
      Submodule.span K (Set.range fun i => toK O K r (b i : Fin r → O)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : (⟨x, hx⟩ : N) ∈ Submodule.span O (Set.range b) := by
        rw [b.span_eq]; exact Submodule.mem_top
      have h1 : x ∈ Submodule.span O (Set.range fun i => (b i : Fin r → O)) := by
        have := Submodule.mem_map_of_mem (f := N.subtype) hx'
        rwa [Submodule.map_span, ← Set.range_comp] at this
      have h2 := Submodule.mem_map_of_mem (f := toK O K r) h1
      rw [Submodule.map_span, ← Set.range_comp] at h2
      exact Submodule.span_le_restrictScalars O K _ h2
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, (b i).2, rfl⟩
  rw [hsp]
  exact (finrank_range_le_card _).trans (by simp)
end DualFramesAlt.SatDVR
