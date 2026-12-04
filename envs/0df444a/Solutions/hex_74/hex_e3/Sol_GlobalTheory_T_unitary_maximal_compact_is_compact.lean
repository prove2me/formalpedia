-- Prove2me | solution 1 for GlobalTheory.T.unitary_maximal_compact_is_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:31:24.278351+00:00
-- url     : https://prove2.me/submissions/3bb5a6bb-adb6-47e0-911a-d083830fc99e

import Mathlib
import Definitions.hex_73.hex_50.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_UnitaryMaximalCompactIsCompact
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_59.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_UnitaryMaximalCompactIsCompactStatement
import Theorems.hex_94.hex_cd.Thm_GlobalTheory_CompanionTheory_UGeo_isCompact_KG_set


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag GlobalTheory.CompanionTheory.UGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool), IsCompact ((S7.KG ε : Subgroup (S7.UJ ε)) : Set (S7.UJ ε)) := by
  first | exact @GlobalTheory.CompanionTheory.UGeo.isCompact_KG_set | exact GlobalTheory.CompanionTheory.UGeo.isCompact_KG_set | (intros; apply GlobalTheory.CompanionTheory.UGeo.isCompact_KG_set <;> assumption)
end _root_.GlobalTheory.T
