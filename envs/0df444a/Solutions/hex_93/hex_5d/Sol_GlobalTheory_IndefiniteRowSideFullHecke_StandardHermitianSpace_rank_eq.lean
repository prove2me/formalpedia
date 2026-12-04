-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.StandardHermitianSpace.rank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:32:44.762028+00:00
-- url     : https://prove2.me/submissions/db72181c-fcc3-4bbe-832d-587647b6b4e4

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c0.hex_00.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_StandardHermitianSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice NumberField Formalism.IndefR.Links
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.StandardHermitianSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.StandardHermitianSpace
theorem _root_.solution (i : Fin D.R.m) : (Vc D i).rank = D.R.nV :=
  D.sp.V_rank _ (Nat.le_add_left 1 _) i.isLt
end GlobalTheory.IndefiniteRowSideFullHecke.StandardHermitianSpace
