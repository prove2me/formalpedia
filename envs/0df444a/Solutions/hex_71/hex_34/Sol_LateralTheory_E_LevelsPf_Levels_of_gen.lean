-- Prove2me | solution 1 for LateralTheory.E.LevelsPf.Levels_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:11:38.521134+00:00
-- url     : https://prove2.me/submissions/0f2fa1a5-5332-4213-bbd2-0db64aad08dc

import Definitions.hex_8a.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_CechLevels_CechLevelsOf
import Definitions.hex_15.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration_LevelsOfGen
import Theorems.hex_25.hex_fd.Thm_LateralTheory_E_LevelsPf_int_of_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LevelsPf
open LateralTheory.E.CechLevelsPf
namespace LateralTheory.E.LevelsPf
theorem _root_.solution (hG : LevelsGen) : LateralTheory.E.CechLevelsPf.Levels := by
  intro A A' _ _ φ I hφ p
  obtain ⟨B, _, χ, ι, l, hl, hc, he⟩ := hG A A' φ I p
  exact ⟨B, inferInstance, χ, int_of_gen φ hφ χ l hl hc, he⟩
end LateralTheory.E.LevelsPf
