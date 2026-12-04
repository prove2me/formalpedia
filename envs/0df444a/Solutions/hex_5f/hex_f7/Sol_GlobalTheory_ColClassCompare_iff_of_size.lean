-- Prove2me | solution 1 for GlobalTheory.ColClassCompare.iff_of_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:44:42.965814+00:00
-- url     : https://prove2.me/submissions/7225be12-6e68-413e-bf6e-963d83024c6e

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_81.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SplitColumnClasses
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_86.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelPrimeSplitsCompletelyInCmField
import Theorems.hex_8d.hex_8a.Thm_GlobalTheory_ColClassCompare_at_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColClassCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses
namespace GlobalTheory.ColClassCompare
theorem _root_.solution {D : D7} (hs : GBig D → BothBig D) (L : LevelData D) :
    ClassNumberFormula₂ D L ↔ ColumnClassNumberAt D L := by
  rw [at_iff]
  exact ⟨fun h _ => h, fun h hg => h (hs hg) hg⟩
end GlobalTheory.ColClassCompare
