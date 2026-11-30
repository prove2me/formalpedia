-- Prove2me | solution 1 for DualFramesAlt.SatDVR.saturated_comap_coordinateMap_of_isPrincipalIdealRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:33:18.675949+00:00
-- url     : https://prove2.me/submissions/6ce64f90-f4ce-4246-9bea-7a7f28aeb89e

import Mathlib
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
import Theorems.hex_52.hex_2b.Thm_DualFramesAlt_SatDVR_algebraMap_ne_zero
import Theorems.hex_fa.hex_a8.Thm_DualFramesAlt_SatDVR_finrank_le_finrank_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.SatDVR
namespace DualFramesAlt.SatDVR
theorem _root_.solution {O K : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ} (W : Submodule K (Fin r → K)) :
    (∀ (a : O) (x : Fin r → O), a ≠ 0 → a • x ∈ (W.restrictScalars O).comap (toK O K r) →
        x ∈ (W.restrictScalars O).comap (toK O K r)) ∧
      Module.finrank O ((W.restrictScalars O).comap (toK O K r)) ≤ Module.finrank K W := by
  refine ⟨fun a x ha h => ?_, ?_⟩
  · rw [Submodule.mem_comap, Submodule.restrictScalars_mem, map_smul,
      ← algebraMap_smul K a] at h
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem]
    have := W.smul_mem (algebraMap O K a)⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ (algebraMap_ne_zero ha), one_smul] at this
  · refine (finrank_le_finrank_span (K := K) _).trans (Submodule.finrank_mono ?_)
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hx
end DualFramesAlt.SatDVR
