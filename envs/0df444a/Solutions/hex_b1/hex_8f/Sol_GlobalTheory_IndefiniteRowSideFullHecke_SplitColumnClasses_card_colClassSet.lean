-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses.card_colClassSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:46:44.688563+00:00
-- url     : https://prove2.me/submissions/9ea2509f-999b-4801-b3e1-8b8a1ea748b7

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_81.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SplitColumnClasses

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG
namespace GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses
theorem _root_.solution (D : D7) (L : LevelData D) (u : D.what₂.Word) :
    Nat.card (ColClassSet D L u) = Nat.card ((D.mem u).C.cls 0) := by
  letI := D.host.cmStar
  exact (Nat.card_eq_of_bijective _ (L u).y_bij).symm
end GlobalTheory.IndefiniteRowSideFullHecke.SplitColumnClasses
