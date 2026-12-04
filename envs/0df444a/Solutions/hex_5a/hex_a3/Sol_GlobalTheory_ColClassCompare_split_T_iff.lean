-- Prove2me | solution 1 for GlobalTheory.ColClassCompare.split_T_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:44:47.258675+00:00
-- url     : https://prove2.me/submissions/7722157c-6cd1-464d-b968-f0059f6ab501

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_81.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SplitColumnClasses
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_86.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelPrimeSplitsCompletelyInCmField
import Theorems.hex_48.hex_f1.Thm_GlobalTheory_ColClassCompare_splitsF_of_splitsCompletely
import Theorems.hex_e6.hex_18.Thm_GlobalTheory_ColClassCompare_levelPrime_splitsCompletely_in_cmField
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
theorem _root_.solution (D : D7) (u : D.what₂.Word) :
    SplitsF D (D.mem u).A.T ↔ SplitsCompletely D.host.E (D.mem u).A.T :=
  ⟨fun _ => levelPrime_splitsCompletely_in_cmField D u, splitsF_of_splitsCompletely D⟩
end GlobalTheory.ColClassCompare
