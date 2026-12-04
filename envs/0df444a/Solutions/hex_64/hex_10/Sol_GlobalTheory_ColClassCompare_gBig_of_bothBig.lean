-- Prove2me | solution 1 for GlobalTheory.ColClassCompare.gBig_of_bothBig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:56:06.261718+00:00
-- url     : https://prove2.me/submissions/231d9504-fec2-4f62-8244-dd5dadfc2c3f

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_81.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SplitColumnClasses
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_86.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelPrimeSplitsCompletelyInCmField
import Theorems.hex_c4.hex_88.Thm_GlobalTheory_ColClassCompare_gBig_iff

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
theorem _root_.solution {D : D7} (h : BothBig D) : GBig D := (gBig_iff D).2 ⟨0, h 0⟩
end GlobalTheory.ColClassCompare
